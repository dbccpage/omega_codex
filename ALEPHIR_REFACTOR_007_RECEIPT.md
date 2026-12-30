# ALEPHIR_REFACTOR_007 receipt: sound layered normalization, transitive axiom census, value-safe structural keys

AuthorityEffect: None.

Scope: TARGET 007 of `ALEPHIR_ADVERSARIAL_REVIEW_001.md`. Phase 01-06 authority, provenance, schema and accounting contracts are kept: no verifier, replay census, export receipt, schema contract, storage check, accounting refusal, sync or export-pool rule was changed. The SQLite schema is unchanged (`user_version = 4`, no new table or column). `verified_mathematical_consolidation` stays refused (`archive-verification-unavailable`) until Phase 10. TARGET 008 was not started.

Labels: PROVED (formal proof), CHECKED (command run here, result shown), ARGUED (written argument, not machine-checked), REPORTED (from the review, not re-run), OPEN (not done).

## Identity

| Item | Value |
|---|---|
| Starting commit | `67bb4a2e22` (main after Phase 06 merge #1863) |
| Branch | `claude/alephir-refactor-07-normalization` |
| Rust | rustc/cargo 1.100.1; `cargo test` (debug) in `src/alephir` |
| Lean | 4.35.0 (`/opt/lean`); `lake build AlephIR aleph-demand-check aleph-export-ir SeparationCapacity NormalFormsAlephIR 'Aleph.«0.0.0.0.0.MinusOne»' 'Aleph.«0.0.0.0.1.Mark»' 'Aleph.«0.0.0.0.2.Relation»' 'Aleph.«0.0.0.0.3.MarkReports»'` in `fm/lean`: success |
| Python | 3.13; `python3 -m unittest discover -s tests -t .` in `omega_engine/alephir` |

## 1. What changed

| Id | Review obstruction | Change | Check |
|---|---|---|---|
| 1a | Universe-parameter order (`u,v` vs `v,u`) and level algebra (`max u 0 = u`, `max u v = max v u`) unnormalized | `domain/normalize.rs`: `level_nf` (max-plus normal form with `imax` reduction) and `l2a_normalize` (level normal form in every `sort` and constant level list, then universe parameters relabelled by first pre-order occurrence, iterated to a fixed point; unused parameters after used ones); key `sha256(["l2a-v1", level_count, tree])` | unit + property tests (§3), live Lean run (§4) |
| 1b | Names compared as display strings | L2a compares names by an injective component encoding (`name_key`); `ir_name_str` maps `a."1"`/`a.1` and `a.«b.c»`/`a.b.c` to one string | `names_are_compared_structurally` |
| 1c | No L2b; instance slots guessed from names | `l2b_normalize`: erases implicit/strict-implicit binder annotations; removes an instance-implicit binder (references become `["inst", Class]`) and collapses an instance constant only when the class is witnessed by an export-ir-v2 `attributes.instance` entry with `status = queried` (class = conclusion head of the instance's type). `proj` and every other constant are kept by name. Confidence `syntactic-lead`, never equivalence | `l2b_removes_only_witnessed_instance_binders`, `projections_and_coercions_never_collide` |
| 1d | `coercion_stripped_type` collapsed `proj` and `inst*`/`to[A-Z]*` constants to `tc_slot` | Both collapses removed: `proj` keeps structure and field index, constants keep their names. Kept: dropping `BinderInfo = 3` binders (their references stay `tc_slot`) and the dual-operator slots (`HMul`/`HAdd` keep only operands). Key hashed with tag `coercion-stripped-v2` | `Prod.fst`/`Prod.snd`, `Int.toNat`/`List.toArray`, `Fin.toNat`/`Int.toNat`, `And.left`/`Subtype.val` keys differ; the Mathlib `mul_inv_cancel_right`/`add_neg_cancel_right` and `Group`/`AddGroup` leads still cluster (existing tests unchanged) |
| 1e | `basis_hint` from constant-name prefixes | `basis_hint` removed; the same column now holds `structural:binders=<n>:head=<const\|bvar\|sort\|lam\|proj\|lit\|other>` (`normalize::structural_bucket`) | `structural_bucket_has_no_names` |
| 1f | No transitive axiom census in Rust | `domain/axiom_census.rs` (§2.3); `aleph-ir axiom-census (--db P \| --jsonl F...)` | §3, §4 |
| 1g | Statement clusters | `aleph-ir normal-forms (--db P \| --jsonl F...) [--min-cluster N] [--limit N] [--member-limit N]`: L2a clusters (with `distinct_type_keys`, so clusters that only universe renaming/level algebra join are counted in `l2a_clusters_beyond_type_key`), L2b leads spanning two or more L2a keys, refusals by code | §4 |
| 1h | Read path | `CorpusStore::for_each_active_record` (one read snapshot, `stale=0`, not superseded; an unparsable `record_json` is an error) | unit tests via JSONL; DB path shares `check_existing_schema` |
| 1i | Docs | `atlas/ANA-000-ALEPH/docs/decisions.md` D028 (partly supersedes D020) | n/a |

## 2. Soundness

### 2.1 Level normal form (ARGUED, CHECKED by property test)

A level denotes a function from parameter assignments to naturals; `imax a b` is `0` if `b = 0`, else `max a b`. `LevelNf` is `max(c, max_i (a_i + k_i))` where each atom `a_i` is a parameter, a free named parameter, or an irreducible `imax`, all naturals. Canonical: `c` is kept only when `c > max k_i` (else `a_i + k_i >= k_i >= c` absorbs it). Rules used, each an identity on the naturals: `succ` distributes over `max`; `max` is associative, commutative, idempotent with per-atom maximum offset; `imax a 0 = 0`; `imax a b = max a b` when `b >= 1` everywhere; `imax 0 b = b`; `imax b b = b`; any other `imax` stays one atom (its arguments normalized). So the normal form denotes the same function as the input.

Kernel agreement (CHECKED): semantic equality is not enough, because L2a claims equality *as Lean sees it*. The first version also distributed `imax` over `max` and over a nested `imax` in its second argument (valid on the naturals). Lean 4.35 rejects both (`(Sort (imax u (max v w)) → Prop) = (Sort (max (imax u v) (imax u w)) → Prop) := rfl` is a type mismatch), so those two rules were removed. `tests/test_phase07_level_kernel_agreement.py` now checks every L2a level merge against Lean: 1,508 levels (random, depth 4, `imax` included, plus hand cases) are clustered by `aleph-ir normal-forms`, and Lean must accept `rfl` for each non-trivial pair of every cluster in one file. Mutation check: run against the first version it fails (Lean rejects 1 of 1,046 pairs); against this version it passes.

Completeness: for `imax`-free levels, two canonical forms that differ give different values at some assignment with values `<= max offset + 1` (if the parameter sets differ, raise the missing parameter; if offsets differ, raise that parameter; if only constants differ, set all to 0). With `imax` atoms the form is sound but not complete (atoms are treated as independent naturals).

### 2.2 L2a keys (ARGUED)

If two declaration types have equal L2a keys, then after the universe renamings σa, σb applied by relabelling, their trees are identical: same de Bruijn structure, binder info, literals, structurally equal constant and projection names, and level-equivalent universe instantiations (2.1, applied pointwise). Relabelling is a bijection on parameter positions and normalization preserves level semantics, so `A[σa]` and `B[σb]` differ only by level-equivalent universe terms, which Lean's level-equivalence check identifies (checked for the level rules by the kernel-agreement test above; arguments elsewhere in the tree are identical). Hence: equal L2a keys imply the two statements are equal up to a universe-parameter bijection and level algebra. Each relabelling iterate is itself such a renaming, so the claim holds whether or not the bounded fixed-point iteration settles.

Not claimed: distinct keys mean distinct statements (no beta, eta, zeta, delta, binder-permutation, or complete `imax` reasoning); equal statements mean interchangeable declarations (bodies, kinds and attributes are not compared); any Lean replay. Refused (no key, counted by code): free variables, metavariables, level metavariables (`["invalid"]`), universe indices outside `level_params`, unknown node shapes, trees deeper than 2048.

### 2.3 Axiom census (ARGUED, CHECKED against a naive closure)

Per declaration: direct dependencies are export-ir-v2 `deps_direct` (type, value and recursor-rule constants) plus, for an inductive, `extra.ctors`, because Lean's `collectAxioms` follows constructors (`Lean/Util/CollectAxioms.lean`, 4.35). Recursor rules are followed although `collectAxioms` does not: a superset, which can only add a reported axiom. The dependency list is treated as incomplete for v1 records, `deps_value_status` other than `complete`/`not-applicable`, public stubs (`kind_status = public-stub-unresolved`, never read as axioms), and inductives without `extra.ctors`. The graph is condensed by an iterative Tarjan SCC pass, sinks first; each SCC gets the union of its members' own axioms, Lean-collected sets (`transitive_status = collected` only) and its external dependencies' sets.

Term: the corpus is one Lean environment, so a name identifies one declaration (two active records with one name are `ambiguous` and their dependents `incomplete`). Mixing exports of unrelated projects that reuse names breaks this term.

Rules that keep false negatives at zero: a declaration is `standard-only` only if its closure is complete (every dependency known, unique in the corpus, and itself complete) or Lean's collected set covers it; otherwise `incomplete`. Any non-standard axiom found is reported whether or not the closure is complete. A collected set that disagrees with a complete closure is listed in `disagreements` (both sets kept). Safety: `unsafe` reachable through dependencies, `partial` reported separately; `safe` only with a complete closure. Axiom identity is the full name; standard = `propext`, `Quot.sound`, `Classical.choice`. Categories are labels only: `sorryAx` → sorry, `Lean.ofReduceBool`/`Lean.ofReduceNat` and Lean 4.35's per-use `<decl>._native.native_decide.ax_*` axioms → native-decide, `Lean.trustCompiler` → trust-compiler, other → custom. Each flagged declaration carries a witness: the shortest dependency path, through tainted declarations only, to an origin of the axiom (the axiom itself, or the deepest corpus declaration whose collected set or out-of-corpus dependency carries it, named in `via_collected`).

## 3. Tests added (CHECKED)

| Test | What it checks |
|---|---|
| `normalize::level_identities` | `max u 0 = u`, `max u v = max v u`, AC, `max (u+1) u = u+1`, `imax u 0 = 0`, `imax u (v+1) = max u (v+1)`, `imax 0 v = v`, `imax v v = v`; `imax u v != max u v`, `u+1 != u` |
| `normalize::level_nf_is_semantics_preserving` | 4,000 random levels (depth 5, `imax` included): normal form equals the input on all 64 assignments in {0..3}^3 |
| `normalize::level_nf_complete_without_imax` | 4,000 random `imax`-free levels: equal value tables on {0..4}^3 imply equal normal forms (more than 100 collisions exercised) |
| `normalize::swapped_universe_params_match` | `a.{u,v}` vs `b.{v,u}` (TARGET 007 counterexample) and `max u 0` inside a statement: equal L2a keys |
| `normalize::level_structure_is_not_merged` | `Sort u` vs `Sort v` conclusions, unused-parameter count, binder info: distinct keys |
| `normalize::projections_and_coercions_never_collide` | `Prod.fst`/`Prod.snd` proj, `Int.toNat`/`List.toArray`, `Fin.toNat`/`Int.toNat`, `And.left`/`Subtype.val`: distinct at L2a and L2b |
| `normalize::l2b_removes_only_witnessed_instance_binders` | no evidence: binder kept; witnessed `Mul`: binder removed, de Bruijn remapped (exact tree); `Mul` vs `Add` stay apart; `not-queried` attributes ignored |
| `normalize::names_are_compared_structurally`, `open_terms_and_bad_indices_refused`, `relabel_permutation_is_reported`, `structural_bucket_has_no_names`, `level_mvar_refused` | as named |
| `axiom_census::five_hop_taint_detected_with_witness` | 5-hop chains to `sorryAx` and `Lean.ofReduceBool`: every declaration on both chains flagged, witness path `top → h4 → h3 → h2 → h1 → sorryAx` |
| `axiom_census::matches_naive_closure_on_random_graphs` | 200 random graphs (3-27 declarations, cycles allowed, 5 axioms): non-standard set equals a naive DFS closure for every declaration; every witness starts at the declaration and ends at the axiom |
| `axiom_census::incomplete_never_reported_clean`, `stub_is_not_an_axiom_and_not_clean`, `collected_census_covers_missing_deps_and_disagreement_is_reported`, `unsafe_and_ambiguous`, `inductive_reaches_axioms_through_constructors`, `mutual_cycle_shares_taint` | as named |
| `normal_forms_op::swapped_universe_theorems_cluster_at_l2a_not_at_type_key`, `census_from_jsonl_and_malformed_line_fails_closed` | end-to-end over JSONL; a malformed line is an error, not a skip |
| `r12_phase07_normalization` (4 tests, CLI) | over the frozen live exports in `src/alephir/tests/fixtures/phase07/` (`P07Taint.lean`, environment and scan mode): 12 non-standard / 10 standard-only, 5-hop witnesses, scan mode never `standard-only`, `{a,b,c}` cluster with 3 type keys, `d` and `fstT`/`sndT` apart, and the DB source (after `aleph-ir ingest`) agrees with the JSONL source |
| `test_phase07_level_kernel_agreement.py` (Python, Lean) | every L2a level merge is accepted by Lean 4.35 `rfl` (above) |
| `expr::coercion_depth_and_coercion_stripped_collapse_group_addgroup_leads` (amended) | proj chain kept; value projections and coercions distinct |

## 4. Live runs (CHECKED)

Native exporter, environment mode, `--include-proofs`, Lean 4.35:

1. `Aleph.«0.0.0.0.1.Mark»` + `Aleph.«0.0.0.0.3.MarkReports»` (132 + 32 records): `axiom-census`: 164 declarations, all `standard-only` (each record carries Lean's collected set), 0 disagreements between Lean's census and the closure, 88 dependency names outside the two modules, safety `safe` 24 / `unknown` 140 (dependencies in `Init` are not in the corpus). `normal-forms`: 164 normalized, 0 refused, 13 L2a clusters, 0 beyond exact `type_key`, class evidence 1 instance (`DecidableEq`).
2. A scratch module (`/tmp`, not committed) with a 5-hop `sorry` chain, a 5-hop `native_decide` chain, a custom `axiom myAx : False` and a user, universe-swapped definitions `a.{x,y}`, `b.{y,x}`, `c.{x,y}` (`max 1 y x`), `d` (different level structure), and `p.1`/`p.2` projections:
   * environment mode: 22 declarations, 12 `nonstandard` (sorry 5, native-decide 5, custom 2), 10 `standard-only`, 0 disagreements; witness for `top` is `top → h4 → h3 → h2 → h1` (`via_collected: h1`, as `sorryAx` lives in `Init`), for `ntop` `ntop → n4 → n3 → n2 → n1`; `usesAx → myAx`.
   * scan mode (no collected census): 2 `nonstandard` (`myAx`, `usesAx`), 20 `incomplete`, 0 `standard-only`: the `sorry` and `native_decide` chains, whose axioms lie outside the module, are reported incomplete, never clean.
   * `normal-forms`: L2a cluster `{a, b, c}` with 3 distinct exact `type_key`s (universe swap and `max` order); `d` separate; `fstT : p.1 = p.1` and `sndT : p.2 = p.2` separate; `fstOf`/`sndOf` cluster because both have type `Nat × Nat → Nat` (statement clustering is by type only).
   * Finding: in Lean 4.35 `native_decide` no longer cites `Lean.ofReduceBool`; it adds an auxiliary axiom `n1._native.native_decide.ax_1_1`. It is flagged as non-standard either way; the category label now recognises it.

## 5. Adversarial self-review (CHECKED where stated)

Assumed every claim wrong and looked for a counterexample.

| Id | Counterclaim tried | Result | Action |
|---|---|---|---|
| R1 | "L2a merges only what Lean identifies" | REFUTED for the first version: Lean does not identify `imax` distribution over `max`/`imax` | rules removed; kernel-agreement test added and mutation-checked (§2.1) |
| R2 | "Name equality is safe": `ir_name_str` maps `a."1"` and `a.1`, `a.«b.c»` and `a.b.c` to one string | REFUTED for display strings | L2a uses the injective `name_key`; test `names_are_compared_structurally` |
| R3 | "A sorry behind an inductive is found": Lean's `collectAxioms` follows constructors, `deps_direct` of an inductive does not list them | REFUTED for the first version | constructors from `extra.ctors` added; an inductive without them is `incomplete`; test `inductive_reaches_axioms_through_constructors` |
| R4 | "native_decide shows up as `Lean.ofReduceBool`" | REFUTED on Lean 4.35 (live run): it adds `<decl>._native.native_decide.ax_1_1` | flagged as non-standard either way; category label recognises it |
| R5 | "Both passes of `normal-forms` see the same corpus" | REFUTED for the first version: each pass opened its own DB snapshot; JSONL files could change between passes | one store and one read snapshot for all passes; JSONL files are SHA-256'd per pass and a change is `input-changed-during-read` |
| R6 | "The witness ends at the axiom" | first version stopped at the first declaration whose collected census named the axiom (`top → h4`) | the witness now walks tainted declarations to the origin (`top → h4 → h3 → h2 → h1`); a search cut by the node bound says `truncated` instead of naming a `via_collected` declaration |
| R7 | "Scan-mode exports can be reported clean" | not found: on the live scan export 0 declarations are `standard-only` | fixture test |
| R8 | "DB and JSONL sources differ" | not found: same counts and clusters | fixture test |
| R9 | "`imax` atoms blow up" | not found after R1: no distribution, so normalization is linear in the level size; recursion bounded by depth 2048 | none |
| R10 | "A negative `universe_count` in a DB row is silently zero" | the first version mapped it to 0 | now a `malformed-record` error |
| R11 | L2b instance matching uses display strings | instance names printed with `«»` escapes do not match the unescaped tree name, so such instances are not collapsed: the lead is narrower, never wider; L2a is not affected | documented |
| R12 | Recursor rules are followed although `collectAxioms` does not | superset: can only add a reported axiom or a disagreement, never hide one | documented (§2.3) |

## 6. Test results (CHECKED)

| Command | Result |
|---|---|
| `cargo test -j 2` (src/alephir, debug), after the adversarial review | 177 passed, 0 failed (lib 96, was 74: +22 normalize/census/op tests; new r12 4; distinctions_parity 2, m1 3, r10 25, r11 4, r2 5, r4 4, r6 11, r7 11, r8 2, r9 10) |
| `python3 -m unittest discover -s tests -t .` (Lean 4.35 on `PATH`, Lake executables and `Aleph.«0.0.0.0.{0..3}.*»` built), after the review | 777 run (261 s; +1 kernel-agreement test), OK: 0 failures, 0 errors, skipped 5, expected failures 1 (same skips and expected failure as Phase 06) |

## 7. Not done (OPEN)

- `head_constant` (`declaration.head_constant`) still returns `None` for `pi`-quantified types: it is the Python-parity legacy key and its column semantics are kept; `conclusion_head` (pi-peeled) is the structural feature, as before.
- L2a/L2b keys and census results are computed on demand by the two commands, not stored (no schema change). Existing databases keep v1 `coercion_stripped_key` values until re-ingested (`coercion-stripped-v2` keys never coincide with them) and name-tier `basis_hint` values until re-ingested.
- `dep_scc_size` and `axiom_profile` are reported by `axiom-census` per flagged declaration and as `max_scc_size`; they are not added to `analyze-families`.
- Retiring the Python duplicates (Phase 06 inventory), Windows live run, `AlephIR/Pilot/Bridge.lean:63:6`, `NormalFormsCore.lean:228`: unchanged, not in this target.
- No Lean replay of any cluster; no claim of mathematical equivalence, verified consolidation or compression.

## Phase 08 handoff

- TARGET 008 (`aleph-ir audit`) can call `application::normal_forms_op::{normal_forms, axiom_census}` directly; both take `CorpusSource::{Db, Jsonl}`.
- Scan-mode exports make the census mostly `incomplete` (dependencies outside the module); environment-mode exports (`--pairs`) carry Lean's collected census and give complete answers.
- Attribute-safe pruning needs `attributes.status = queried` (environment mode); scan mode reports `not-queried`.
