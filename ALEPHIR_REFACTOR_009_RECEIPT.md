# ALEPHIR_REFACTOR_009 receipt: `aleph-ir mine-schemas`, higher-order statement schemas, binary DAG archive, bounded e-graph

AuthorityEffect: None.

Scope: TARGET 009 of `ALEPHIR_ADVERSARIAL_REVIEW_001.md`. Phase 01-08 authority, provenance, schema, accounting, sync, export-pool, normal-form, census and audit contracts are kept unchanged: no existing command, schema version or store layout changed. `verified_mathematical_consolidation` stays refused (`archive-verification-unavailable`) until Phase 10. TARGET 010 was not started.

Labels: CHECKED (command run here, result shown), ARGUED (written argument, not machine-checked), OPEN (not done).

## Identity

| Item | Value |
|---|---|
| Starting commit | `ad4a5fcd` (main, after Phase 08 merge `d9a252cc` and #1864) |
| Branch / PR | `claude/alephir-refactor-09-schemas`, draft PR (see PR body) |
| Rust | `cargo test -j 1` per test target in `src/alephir`, memory capped (`ulimit -v 6 GB`), see §6 |
| Lean | 4.35.0 at `/opt/lean`; `lake build AlephIR aleph-demand-check aleph-export-ir` and the 11 frozen-split `Aleph.«…»` modules in `fm/lean`: success |
| Python | no Python file changed in this phase; the Phase 08 result (785 run, OK) is not re-run |

## 1. What was built

| Piece | File | What it does |
|---|---|---|
| Higher-order anti-unifier, matcher, instantiation | `src/alephir/src/domain/schema_mine.rs` | Least general generalization of two statements with **composite subterm holes** (differing heads, composite vs leaf, binder bodies and domains), **universe-level holes** (`["?u",k]`), and **binder-prefix abstraction** (pattern holes under a shared binder prefix). Binder info, constant names, projection indices and `let` flags are never generalized. |
| Binary DAG archive `aleph_ir.schema-dag/v1` | `src/alephir/src/domain/schema_codec.rs` | Hash-consed node table (LEB128 varints, backward child deltas), string table, schema table, entry table (literal or schema + substitution). Replaces JSON for archives. Decoder fails closed on bad magic, version, kinds, indices, forward references, truncation, trailing bytes and expansion past 2^27 values. |
| Typed e-graph prototype | `src/alephir/src/domain/egraph.rs` | Hash-consed e-graph with congruence closure, e-matching, saturation with node budget and iteration cap; rules come only from exported Lean theorem records; every union logs its rule or congruence. |
| Command | `src/alephir/src/application/schema_mine_op.rs`, CLI `aleph-ir mine-schemas` | Train-only mining and greedy byte-MDL selection, held-out matching, both archives decoded and every statement rebuilt, bytes with TARGET 004's compressors (`account_io::zlib9_len`, `zstd19_len`), decoder source charged, e-graph over both splits. |
| Reproduction | `omega_engine/alephir/experiments/schema_mining/run_phase09.sh`, reports in `.../schema_mining/results/` | Exports both corpora and reruns both commands. Rule fixture `src/alephir/tests/fixtures/phase09/rules.records.jsonl` (12 theorem records from `aleph-export-ir --env-query`). |

```
aleph-ir mine-schemas --train <jsonl>... --heldout <jsonl>... [--rules <jsonl>]
   [--train-source <.lean>]... [--heldout-source <.lean>]... [--out <dir>]
   [--pair-window N=4] [--min-weight N=4] [--max-candidates N=400]
   [--egraph-node-budget N=200000] [--egraph-iterations N=8] [--limit N=20]
```

## 2. Rules and why they hold

| Obligation (TARGET 009) | How it is met | Label |
|---|---|---|
| Every schema + substitution rebuilds the exact statement, `BinderInfo` and universe parameters kept | After encoding, each archive is decoded again and every entry rebuilt (`instantiate`) and compared with the export by canonical JSON equality of the type tree, plus name and level-parameter count; one mismatch refuses the run. Binder info is part of the tree. `["u",i]` with `i ≥ level_count` is refused (`universe-out-of-range`). | CHECKED (every statement of both runs, §3) |
| Capture: `λ x, f x` vs `λ x, g y` must not give ill-scoped substitutions | A hole over closed terms is *closed* (reusable, accepts only closed terms). A hole over terms that mention enclosing binders is a linear *pattern* hole bound to its exact depth `d` and accepts only terms whose loose variables are `< d`. Input with a loose variable at the root is refused (`ill-scoped`). | CHECKED (unit test `nested_binder_capture_is_never_ill_scoped`), ARGUED (a substitution placed at the depth it was taken from refers to the same binders) |
| Universe-level mismatch rejected | level holes are separate from expression holes (`hole-kind`); a literal `["u",0]` cannot be instantiated for a 0-parameter declaration | CHECKED (`universe_holes_and_universe_mismatch`) |
| Every e-graph union cites a kernel-checked Lean rewrite | Rules are built only from `export-ir-v2` records of Lean theorems (`kind = theorem`, read from a compiled environment by `aleph-export-ir --env-query`). Each union logs `Rule(<theorem>)` or `Congruence(<op>)`. Admissible rules: monomorphic, `Eq`/`Iff` conclusion, binder-free sides, every theorem variable on the source side, never as an application head. | CHECKED (rule names in every report; refusal test), ARGUED (typing of a match, `egraph.rs` header) |
| AC must not loop or merge non-AC operators | Saturation stops at the node budget or iteration cap and says which; `a-b`/`b-a` and `a+b`/`a*b` stay apart; bound variables are tagged with the hash of their binder-type context so `#0 : Nat` and `#0 : Bool` are different nodes. | CHECKED (4 e-graph unit tests) |
| Held-out MDL counts schemas, substitutions, residuals and decoder | The held-out archive carries the whole accepted dictionary (used or not), every substitution and every literal residual; the verdict adds the zstd-19 size of `schema_mine.rs` to the candidate, and `schema_codec.rs` to both sides against `.lean`. | CHECKED |

## 3. Results (CHECKED, `results/*.json`, rerun bit-identical archives)

Statements only (type trees), names included in both archives. Match rate = held-out statements encoded through a schema; "heavy" = schema with ≥ 8 non-hole nodes.

| Corpus | Split | Statements | Encoded by schema | Heavy | Binary DAG zstd19 | Schema archive zstd19 | `.lean` zstd19 | Rebuilt exactly |
|---|---|---|---|---|---|---|---|---|
| Aleph frozen split (`substitution_compression/corpus/split_manifest.json`, family-disjoint) | train | 370 | 199 | 170 | 23,527 | 21,338 | 18,632 | 370 |
| | **held-out** | **1,292** | **108 (8.4%)** | 89 | **95,425** | **95,978** (+ decoder 6,547 = 102,525) | 64,412 | 1,292 |
| `Init/Data/{Nat,Int,List}` of Lean 4.35 (module-alternating split, same families) | train | 4,163 | 3,208 | 1,964 | 343,427 | 281,999 | 147,998 | 4,163 |
| | **held-out** | **1,847** | **1,569 (85%)** | 855 | **152,285** | **125,133** (+ decoder = 131,680) | 71,530 | 1,847 |

Verdicts:

- Held-out match rate is above 0% on both corpora (old `anti_unify`: 0/1,258). On the family-disjoint Aleph split it is 8.4% and the schema archive **loses** to the plain binary DAG after zstd (95,978 vs 95,425 before the decoder). On Init it is 85% and the archive **wins** by 13.5% after zstd including the decoder (131,680 vs 152,285). Most Init matches come from binder-prefix schemas (`∀ {a b : Nat}, ?body`); 855 of 1,569 use a heavy schema.
- **Both lose to `.lean + zstd`**, even though `.lean` also carries proofs, comments and formatting that the archives do not: elaborated statements (explicit type, instance and universe arguments) are about twice the size of surface source after compression. This is the honest negative the target allowed for; it supports neither M1 nor M3 compression claims.
- Mining 4,163 train statements took 1 m 55 s (release, one thread); the Aleph run 5 s.

E-graph (rules: `Nat.add_comm/assoc/zero/zero_add`, `Nat.mul_comm/assoc/one/one_mul`, `And.comm`, `and_assoc`, `Or.comm`, `or_assoc`, both directions where admissible):

| Corpus | Stop | Nodes | Rule unions | Congruence unions | Clusters equal modulo rewrites |
|---|---|---|---|---|---|
| Aleph (1,662 statements) | node budget (4 iterations) | 183,618 | 111,782 | 5,924 | 0 |
| Init (6,010 statements) | iteration cap (8) | 99,475 | 6,439 | 1,546 | 93 |

Init examples: `Nat.add_left_inj` / `Nat.add_right_cancel_iff` / `Nat.add_left_cancel_iff` / `Nat.add_right_inj` (commuted variants); `Nat.gcd_add_mul_left_right` family. Caveat found in review (R9): some clusters are statements that become `X = X` modulo AC (`Nat.mul_assoc`, `Nat.mul_right_comm`, `Nat.mul_left_comm`): they are equivalent because each is an AC tautology, not because one restates the other. On the Aleph corpus `And` associativity/commutativity filled the budget.

Mathlib.Algebra.Group.* (N = 4,026) was **not** run: Mathlib is not in this repository or container. OPEN.

## 4. Adversarial self-review

Assumed every claim wrong and looked for a counterexample.

| Id | Counterclaim tried | Result | Action |
|---|---|---|---|
| R1 | "Decoding an archive is bounded": node k = `[k-1, k-1]` gives 2^k values from k nodes | REFUTED: the first decoder materialized trees while reading the node table; the test process was killed for memory | decoder keeps raw nodes, charges the expanded size of each schema/entry before building (`MAX_EXPANDED_VALUES = 2^27`), no memo; test `exponential_dag_bomb_is_refused` |
| R2 | "A rebuilt statement can differ from the export" | not found: every statement of 4 archives per run rebuilt and compared; the CLI test decodes the written archive independently | `verify_archive`, r14 test |
| R3 | "Held-out data leaks into mining" | mining and selection read train only; a held-out record whose name is also in train is dropped and counted (`duplicate_names_dropped`) | r14 test `duplicate_names_across_splits_are_dropped_not_leaked` |
| R4 | "A substitution can capture or dangle" | closed hole given `#0`: refused; pattern hole given `#1` at depth 1: refused; pattern hole moved one binder shallower: no match | unit tests |
| R5 | "A hole tag in data is read as a hole" | input trees with `["?",k]` / `["?u",k]` are invalid (`malformed-tree` / `malformed-level`), kept literally and still rebuilt exactly | r14 test |
| R6 | "The verdict hides the decoder or the dictionary" | the held-out archive includes all 117 / 41 accepted schemas; decoder source zstd added | as designed |
| R7 | "An e-graph match is ill-typed" | ARGUED only: a match is a subterm of a well-typed elaborated statement, every variable sits in an argument position of a fully explicit spine, no variable heads, no binders in patterns. Not replayed in Lean. | OPEN for Phase 10 (replay unions as `Eq.mpr`/`propext` chains) |
| R8 | "Bound-variable leaves merge across contexts" | REFUTED by design: leaves carry the binder-type context hash; test shows `#0:Nat` and `#0:Bool` are two nodes | test |
| R9 | "Every modulo-rewrite cluster is a restatement" | REFUTED: AC tautologies (`Nat.mul_assoc` vs `Nat.mul_right_comm`) fall in one class because both sides of each collapse | stated in §3; clusters are labelled candidates, never consolidation |
| R10 | "85% held-out match on Init means general schemas" | partly REFUTED: the Init split alternates modules inside the same families, and most matches are binder-prefix templates; the family-disjoint Aleph split gives 8.4% | heavy-schema counts added; both splits reported |
| R11 | "Runs are reproducible" | second run (`run_phase09.sh`) wrote byte-identical archives | CHECKED with `cmp` |

## 5. Tests (CHECKED)

New: `schema_mine` 7 unit tests, `schema_codec` 4, `egraph` 5, `tests/r14_phase09_schemas.rs` 6 CLI tests (frozen Phase 08 export, synthetic family, reserved tags, duplicate names, e-graph rules from theorem records, split required).

## 6. Test results

`/tmp/p09/suite.sh`: `ulimit -v 6000000`, then for each target `cargo test -j 1 (--lib | --test T) -- --test-threads=2` (debug). A single `cargo test -j 2` over all targets was killed twice by the container's memory limit, so the suite is run target by target.

| Target | Result |
|---|---|
| lib | 119 passed (was 103: +7 `schema_mine`, +4 `schema_codec`, +5 `egraph`) |
| r10 / r11 / r12 / r13 | 25 / 4 / 4 / 5 passed |
| r14_phase09_schemas (new) | 6 passed |
| r2 / r4 / r6 / r7 / r8 / r9 | 5 / 4 / 11 / 11 / 2 / 10 passed |
| distinctions_parity / m1_cli_contract | 2 / 3 passed |
| **Total** | **211 passed, 0 failed** (Phase 08: 189) |

## 7. Not done (OPEN)

- Mathlib.Algebra.Group.* acceptance run (no Mathlib here).
- E-graph unions are cited, not replayed: no Lean term transports one clustered statement to another. Universe-polymorphic rules and rules with binders are refused rather than handled.
- Proofs are not encoded or re-synthesized; M3 stays unmeasured.
- Schemas are syntactic templates, never elaborated as Lean theorems (L6 subsumption `∀x, Φ x ⊢ Φ t` is not proved).
- The Python `dag-strings` baseline was not rerun; the baseline is this module's binary DAG.
- Mining is quadratic-ish (candidates × statements); fine at 4k statements, not benchmarked at 100k.
- Unchanged from Phase 08: universe-permuted duplicates, Lake-dependency projects, `Bridge.lean:63:6`, `NormalFormsCore.lean:228`.

## Phase 10 handoff

- `domain::schema_codec::decode` + `domain::schema_mine::instantiate` give, for each archive entry, the exact statement it rebuilds: the map from substitution to declaration that Phase 10's archive verification needs.
- `EGraph::unions` lists every union with its theorem; a Phase 10 replay can turn a cluster's union path into a Lean `Eq`/`Iff` chain and run the hardened verifier on it.
- Lean 4.35 install in a fresh container: release `.tar.zst`, unpack with python `zstandard` into `/opt/lean`. Full `cargo test` in one process was killed for memory twice on this box; run targets one by one with `-j 1` (§6).
