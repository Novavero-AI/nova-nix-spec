# nova-nix-spec

Lean models of the Nix store layer, build trust, Metamath's proof rule and hex0,
the proofs about them, and a proof checker that can be built from a seed.

The models are written by hand. A theorem is about a model, not about the program
it is modelled on, except in `Seed.lean`, whose theorems are about the bytes of
pinned files.

- `NixLayer.lean`: ATerm strings, the store path fingerprint, the hash quotient.
  An escaped string reads back as itself. In one store directory, a fingerprint
  whose digest and name hold no colon determines its type, digest and name. Two
  derivations with equal hashes are equivalent, which disregards how a
  fixed-output derivation is fetched, or the hash function has a collision.
- `Trust.lean`: diverse double-compiling, and a trust list over a build tree,
  including checked edges and what shared ancestry does to them. Running a
  program is a pure function in this model.
- `Metamath.lean`: Metamath's proof rule, a pure checker, and the proof that the
  checker only accepts what the rule derives. Parsing, block scoping and the
  decoding of compressed proofs are outside it, and it is not a proof of
  `mmcheck`.
- `Hex0.lean`: hex0 as a pure function, and the proof that a `#` comment line
  added outside a comment leaves its output as it was. The rule is the one the
  Windows PE32 seed is written to. The upstream Linux x86 seed also takes `G` and
  `g` as a digit worth 16. That a seed follows the rule is tested, not proved.
- `Seed.lean`: each hex0 seed, Linux x86 and Windows PE32, is exactly what
  `Hex0.decode` makes of its annotated source.
- `Decode.lean`: `decode`, which writes what `Hex0.decode` makes of a file. CI
  runs it beside each real seed on the same inputs
  (`scripts/seed_behaviour.py`).
- `checker/`: `mmcheck`, a Metamath proof checker.
- `experiments/`: small standalone files, which neither the build nor the axiom
  audit covers.

Building needs elan, which installs the Lean version `lean-toolchain` names, and
Python 3; the checker tests also need a C compiler.

`Seed.lean` is about the pinned seed files, which it reads from
`Seed/Bytes.lean`. That file is not tracked. Write it from checkouts of
[bootstrap-seeds](https://github.com/oriansj/bootstrap-seeds) and
[stage0-pe32](https://github.com/Novavero-AI/stage0-pe32) at the commits
`BOOTSTRAP_SEEDS_REF` and `STAGE0_PE32_REF` in
[ci.yml](.github/workflows/ci.yml), then build:

```sh
python3 scripts/seed_bytes.py BOOTSTRAP_SEEDS_DIR STAGE0_PE32_DIR
lake build
lake env lean scripts/AxiomAudit.lean
```

`scripts/AxiomAudit.lean` fails unless every declaration in the five libraries
rests on no axiom beyond `propext`, `Classical.choice` and `Quot.sound`, so a
`sorry`, a `native_decide` or a declared `axiom` fails it.

## mmcheck

`mmcheck database.mm` exits 0 when it can read the whole database and every `$p`
proof in it checks, and otherwise refuses with a reason and exits 1. It holds no
logic of its own: the axioms are the database's `$a` statements. A proof
containing `?` is refused, and so is a database past one of the size limits
`mmcheck.c` defines.

It is written in the C subset M2-Planet compiles, so the stage0 ladder can build
it with no other compiler.

- `checker/run-suite.sh CHECKER SUITE_DIR` runs a built checker over the
  databases of a
  [metamath-test](https://github.com/david-a-wheeler/metamath-test) checkout
  and compares each verdict with the one that suite publishes.
- `checker/tests/compare_rules.py CHECKER` runs small databases, each for one
  rule, and requires the verdict each names. On the few where `mmcheck` and
  `verify.py` read the specification differently, which the script lists, it
  requires `mmcheck`'s.
- `checker/tests/rules_test.py VERIFY_PY` runs `verify.py`, a second verifier in
  Python, over the same databases, and checks the reason for each refusal where
  the case names one.
- `checker/tests/compare_mutants.py SEED CHECKER SUITE_DIR DIVISOR` corrupts the
  tokens, statements and proofs of real databases and requires the verdict of
  `verify.py`. Mutants are built from the databases' tokens, with comments
  dropped and single spaces between, and none of those databases includes a
  file, so bytes, comments, white space, includes and end of file are left to
  the rule cases.
- `checker/tests/kill_checks.py SUITE_DIR WORK_DIR` removes each check from
  `mmcheck.c` in turn, except capacity limits, invariants no input reaches and
  the checks on opening and reading a file, and requires a test to notice.
- `checker/build-linux.sh STAGE0_PE32_DIR OUTPUT` builds it as a static 32-bit
  Linux binary with the M2-Planet and mescc-tools of a stage0-pe32 checkout at
  `STAGE0_PE32_REF`, submodules included, built first as ci.yml's `linux` job
  does.
- `checker\build-windows.cmd STAGE0_PE32_DIR OUTPUT_DIR` builds it as
  `OUTPUT_DIR\mmcheck.exe` with the tools `x86\mescc-tools-mini.cmd` builds
  from the seed in a
  [stage0-pe32](https://github.com/Novavero-AI/stage0-pe32) checkout at
  `STAGE0_PE32_REF`, submodules included, as ci.yml's `windows` job does.

## Contributing

Use [GitHub issues](https://github.com/Novavero-AI/nova-nix-spec/issues) for bugs
and questions. Planned work is on the
[Nova roadmap](https://github.com/orgs/Novavero-AI/projects/1).

## License

Apache-2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
