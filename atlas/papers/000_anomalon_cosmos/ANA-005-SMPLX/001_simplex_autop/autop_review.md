# AutoP review: Python test path, corpus, compiler use, and a Lean-to-machine IR

Reviewed folder: `atlas/papers/001_simplex_cosmos/001_simplex_autop`.
Date of the run recorded below: 2026-12-08.
This document sits beside `autop_defined.md`. It records what the shipped Python path did, what the `.atp` files are for, which AutoP layers exist here, and one IR sketch. It does not implement a compiler, and it does not delete any `.atp` file.

## 1. Python testability: blocked before `autop-check`

Command, from the repo root:

```text
py -3.12 -m pytest -q atlas/papers/000_anomalon_cosmos/ANA-005-SMPLX/001_simplex_autop/tests --basetemp={SCRATCH}/autop_pytest
```

Result: **blocked**. Exit code **2**. Pytest printed `1 error in 4.00s` and `Interrupted: 1 error during collection`.

Collection of `tests/test_verify_autop_coal_census.py` fails at its import:

```text
from omega_simplex_autop.scripts import verify_autop_examples as verifier
ModuleNotFoundError: No module named 'omega_simplex_autop'
```

There is no `omega_simplex_autop` package in this tree. Because collection aborted, `tests/test_autop_check_timeout.py` never started. That second file is the one that inserts `scripts/` on `sys.path` and imports `verify_autop_examples` directly. The log therefore does not show the verifier module as importable, and it does not show a call to `autop-check`.

`scripts/verify_autop_examples.py` was not launched. The plan allows that launch only after the pytest log shows the script importable without a missing compiler. This log does not.

What the suite would have tested, had collection succeeded, is still visible in the source, and it is not a parse of the atlas `.atp` files:

- `test_verify_autop_coal_census.py` builds a synthetic JSON report (`total_files` 97, `pass_rate` 100.0, `diamond_count` 88, `coal_count` 9) and compares it with `check_coal_invariants` and `verify_yaml_contract`. Those functions compare a report dict to tables. They do not open an `.atp` file.
- `test_autop_check_timeout.py` monkeypatches `subprocess.run` to raise `TimeoutExpired` and expects `RuntimeError` matching `AUTOP_CHECK_TIMEOUT`, with the timeout equal to `AUTOP_CHECK_TIMEOUT_SECONDS` (900). It never reaches a binary.

`verify_autop_examples.py` itself is a harness around a compiler, not a Python parser:

- `check_bom_and_quarantine` reads `*.atp` in one directory, rejects a UTF-8 BOM, and flags a line whose first token, after stripping `//` comments, is exactly `metric` or `repair`.
- `main` sets `examples_dir = repo_root / "omega_simplex_autop" / "examples"`. `find_repo_root` stops when it sees `.agents` or `omega_simplex_autop`. `.agents` exists at the repo root, so the root resolves, and the examples path does not: `omega_simplex_autop` is absent. A glob of a missing directory yields no files and no errors, after which `main` prints a line that says 97 textbook files were checked. That print is a constant in the source. It is not a census.
- `run_compiler_verification` then runs `cargo run --bin autop-check -- --dir <textbook> --cohomology --strict --json`, with cwd `repo_root/omega_engine/crates_rs/auto_p` and a 900 second timeout. That crate directory is absent. A Cargo.toml that names a bin `autop-check` exists at `code/rust/autop/auto_p/Cargo.toml`. The harness does not use that path. This review did not build or run that crate.
- `EXPECTED_COAL_INVARIANTS` and `examples/autop_examples.contract.yaml` store a claimed distribution (textbook total 97, pass rate 100.0, diamond 88, coal 9) and Betti tables for nine names (`l015_measure_probability`, `l076_monads`, `l101_mmo_core`, `l161_universal_synthesis`, `l166_susskind_holography`, `l169_fsp_variance`, `l291_wittgenstein_silence`, `l296_omniversal_synthesis`, `meron_cluster`). Those numbers are claims in the harness. This run did not measure a pass rate, a Betti number, or a Diamond or Coal count.

A pytest-asyncio warning about `asyncio_default_fixture_loop_scope` printed before the collection error. It is unrelated to AutoP.

## 2. Keep the `.atp` corpus

**Verdict: keep** the textbook examples, the `paper_*.atp` drafts, and `unified_specification.atp`. Leave them on disk. Do not delete them and start again on the evidence of this run.

A directory listing, which is not a parse, found:

| Group | Count | Where |
| --- | ---: | --- |
| Textbook `*.atp` | 97 | `examples/textbook/` |
| `paper_*.atp` | 28 | `examples/` |
| All top-level `*.atp` | 29 | `examples/`, including `unified_specification.atp` |
| All `*.atp` under `examples/` | 126 | textbook plus the 29 top-level files |

The on-disk textbook count matches the contract's claimed total of 97 files. Matching a count is not a parse result.

A separate first-token reading of those 126 files found no UTF-8 BOM and no line whose first code token is `metric` or `repair`. First tokens that do appear include `category` (37), `manifold` (22), `operator` (22), `functional` (15), `law` (6), `sheaf` (6), `type` (5), and one file whose first token is a quotation mark. That reading is not `verify_autop_examples.py`, and it is not `autop-check`.

What the grammar in this folder actually checks, on paper:

- `grammar/atp_grammar.ebnf` is a large geometric grammar (manifolds, morphisms, sheaves, operads, and the rest). Section 16 marks many declarations `[IMPLEMENTED]`, meaning "EBNF + lexer token + parser dispatch present". No such parser lives in this folder. `grammar/AutoP.g4` is an ANTLR grammar. As `backlog.md` already says, ANTLR supplies syntax. It does not decide what `cohomology`, `operator`, or `proof` mean.
- Section 15 quarantines `metric` and `repair` because they encode an objective or a search loop. The same section bans a long list that a compiler would need, including `match`, `case`, `induction`, `compute`, and `run`.
- The Python quarantine is narrower than section 15. It flags only a first token of `metric` or `repair`, and `main` applies it only to the textbook directory. `paper_000.atp` uses `certify RepairConvergence`, `observe gradient_repair`, and `emits rust`. The word repair appears in a comment and inside an identifier. The first-token rule would not flag that file. `l001_power_series.atp` is a descriptive `sheaf FormalPowerSeries` specimen with a Cauchy–Hadamard morphism. It is a mathematical note in declaration form, not an executable program.

Why replacement is the wrong move now: nothing in this run parsed the files, so there is no parse-failure census that would justify throwing them out. They are the historical specimen of what the grammar was trying to say, including drafts that already separate `proof` (Lean), `certify` (finite data), and `observe` (experiment). A future in-tree parser should grow a small new example set that it actually accepts. That set can sit beside this corpus. Deleting the corpus first would erase the only record of the intended declarations.

## 3. Develop AutoP only as a claim grammar

**Develop AutoP-0 and AutoP-Core later, as a claim language. Do not develop this folder as the Lean-to-machine-code compiler.**

`autop_defined.md` names seven layers. This folder contains the following, and only the following:

| Layer | In this folder | What is actually here |
| --- | --- | --- |
| AutoP-0 | Named, and partly echoed by examples | The MSS-6 vocabulary: invariant, detect, contract, obligation, evaluator, observe, certify. Present as prose, and in fragments such as `paper_000.atp`. No checker accepts it. |
| AutoP-Core | Named | The trusted kernel: contract, obligation, witness, failure, oracle, certification. Present as prose and as the shape of `autop_examples.contract.yaml` (`authority_effect: evidence_only`, `runtime_enforcement: false`). No kernel runs here. |
| AutoP-Bridge | Named only | No translator from MSS artifacts into AutoP objects. |
| AutoP-Lean | Named only | No Lean 4 development of AutoP semantics in this folder. |
| AutoP-Runtime | Named only | No Rust evaluator, registry, or witness checker in this folder. The harness looks for one under `omega_engine/crates_rs/auto_p` and does not find it. |
| AutoP-Gate | Named only | The GödelGate sentence is in `autop_defined.md`: AutoP cannot certify its own total consistency. Nothing here enforces that rule, and this review does not close it. |
| AutoP-OraclePack | Named only | No emitted package for an external checker. |
| Machine code | Absent | No instruction selection, no object code, no stack machine. |

The geometric EBNF and `AutoP.g4` are a third thing, larger than AutoP-0. They are a syntax for mathematical structures. `backlog.md` already draws the useful line: a typed structural specification can emit scaffolds for fragments whose semantics are licensed, and "perfect Rust or Python from arbitrary AutoP" fails. The architecture it sketches (grammar, parser, AST, typed IR, semantic passes, lowering, emitters) is not implemented in this folder.

AutoP is useful if it stays a grammar of governed claims: a contract says what would count as success, an obligation names the statement, a witness is a proof or an explicitly external oracle, a failure is a recorded miss, and `observe` never discharges `certify`. That split is the right front door for a later compiler, because it stops an experiment or a Betti table from being treated as a proof.

AutoP is not useful as the compiler front end in its present shape. The status matrix's `[IMPLEMENTED]` rows have no parser here. The quarantine bans the elimination and evaluation forms a lowering needs. Diamond and Coal counts are harness claims, not a compile success criterion. Pointing a future `autop-check` at 126 unparsed specimens and expecting machine code would compile the ambition, not the math.

The condition for any further AutoP work is small and local: retarget the harness at this folder, put a parser in tree for a tiny AutoP-Core subset, and accept a few new examples with that parser. Until that exists, more grammar surface area makes the compiler harder.

## 4. Alternative: ClaimKernel

One IR, three levels. This is a sketch. It is not a compiler, and it is not implemented here.

### Source

Lean 4, or a successor with the same four judgments: `type`, `define`, `theorem`, `check`. A file is a sequence of declarations. Each `theorem` carries assumptions, a statement, and either a proof term or an explicit hole.

An AutoP-Core obligation may enter as a second surface syntax, and only that surface: `contract`, `obligation`, `witness`, `failure`, `oracle`, `observe`, `certify`. Elaboration turns an obligation into the same core term as a Lean declaration. The geometric AutoP grammar (sheaf, manifold, Langlands, and the rest) does not enter this pipeline. A sheaf declaration becomes a core term only after a person writes the corresponding Lean (or successor) definition.

### Core

A dependently typed term language, small enough to typecheck:

- `Sort`, `Pi`, `Lam`, `App`, `Let`, `Const`, `Inductive`
- `Obligation { name, assumptions, statement, witness }`, where `witness` is `Proof(term)`, `Oracle(name)`, or `Absent`
- Two edges that the term language keeps apart: `certify(obligation)` requires `witness` to be `Proof` or a named `Oracle`; `observe(name, record)` stores an experiment and does not change `witness`

Typing and conversion are the Lean kernel's job (or the successor kernel's job) for every term outside the fragment below. ClaimKernel does not re-prove Lean. It calls it.

### Machine target

Only a fragment named FiniteExact lowers to instructions: integers, rational numbers, and finite graphs and paths whose sizes are concrete. The machine is a stack machine with `CONST`, `ADD`, `MUL`, `LOAD`, `CALL check_eq`, and `HALT`. `check_eq` returns a boolean witness for an equality in that fragment. A `certify` whose statement is FiniteExact can be discharged by a successful `HALT` with that boolean.

Every other proof stays a kernel call. A cohomology class, a path induction, or an uninterpreted `proof` block in an `.atp` file is `Oracle` or `Absent` until a Lean term exists. No declaration emits Rust, Python, or machine code merely because it parsed.

### What this path keeps from AutoP

- The AutoP-Core split: contract, obligation, witness, failure, oracle, certification.
- The separation of `observe` from `certify`, already written into `paper_000.atp`'s header (`proof` to Lean, `certify` to a finite checker, `observe` to an experiment).
- GödelGate: the kernel does not certify its own total consistency. An oracle is an external name, never a self-issued pass.
- The quarantine of `metric`, `repair`, and `optimize` on the claim surface, so a search policy cannot disguise itself as a proof.

### What this path drops from AutoP

- Diamond, Coal, and the Betti tables as evidence that a compile succeeded.
- `AutoP.g4` and the geometric EBNF as the semantics of the compiler. They remain a archive of intended mathematics.
- The section 16 `[IMPLEMENTED]` matrix as a claim about this tree.
- The section 15 ban on `match`, `case`, `induction`, `compute`, and `run` as a rule for the core. Those forms belong in the core IR and in the Lean kernel. They stay banned on the claim surface, where they would smuggle an evaluator into a certificate.
- Emission of Rust or machine code from an `.atp` proof block that has no FiniteExact term and no kernel proof.
- The harness paths `omega_simplex_autop/examples` and `omega_engine/crates_rs/auto_p` as the location of the corpus or the compiler.

ClaimKernel is the conservative sketch from the paper folder alone: outside FiniteExact, it still calls a Lean kernel. That call is the wrong end state once `code/rust/autop` and `code/rust/atpu` are in view.

## 5. Successor: AutoP-Q

Read on 2026-12-09, after this review's first commit. The design is `autop_q.md` in this folder.

`code/rust/autop` is three crates. `auto_p` is a diagram compiler: PTIR bytecode (`ATPB`), an emitter that prints Rust source calling `FiniteCategory`, and a codegen path that prints QIR text for braid intrinsics. Its Lean bridge and engine siblings are stubs. `autop_s1` is a finite hidden-chord language whose verifier enumerates 16 vertex labelings and does not call the planner. `autop_s2` is `omega.finite.v1`: pure records, relations, and one action that may observe by lowering to S1. `code/rust/atpu` is the exact algebra machine. `omega_atpu` proposes a rank, a Betti number, or a persistence pair, and a host checker admits it by matrix comparison. `atpu_c5` is a 128-byte USB protocol for a Pico 2 image that this tree has not flashed.

AutoP-Q is the language an agent writes. A question admits a carrier, a budget, and a demanded verification class, then lowers to one of those checkers. The receipt is the proof. Lean, Rust, and Python stop being the agent's source and object code. Rust remains the metal of the checkers. An open proof is a stop, not a kernel call. PTIR opcodes, emitted Rust, and emitted QIR are not the instruction set. The Pico frame is a protocol until a board is measured. The `.atp` corpus stays on disk. The pytest result in section 1 is unchanged: exit 2, collection blocked, `autop-check` not reached.
