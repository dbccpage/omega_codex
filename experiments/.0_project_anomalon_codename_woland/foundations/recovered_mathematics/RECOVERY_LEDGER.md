# Anomalon Foundations — Recovery Ledger

> Merged in Phase 3. The files 000 to 007 described here were folded into `Recovery/`. See [PHASE3.md](PHASE3.md) for where each result went. The text below is the original record.

Branch: `glm/foundations-mathematical-recovery-001` (from `origin/main` @ `e310982`).
Toolchain: `leanprover/lean4:v4.35.0` (core only; no Mathlib; no `sorry`; no `native_decide`; no new axioms).
Output dir: `experiments/.0_project_anomalon_codename_woland/foundations/recovered_mathematics/`.
Compile: from this directory run `lean -o build/<mod>.olean <mod>.lean` for 000–004 and 006–007; for 005 additionally `LEAN_PATH=$PWD/build` (it imports 000).

## Status of this delivery

All eight Lean files compile clean (exit 0, zero errors, zero `sorry`) with the pinned toolchain. The per-file axiom audits are printed at the end of each file via `#print axioms`; 57 audited theorems: 32 fully constructive (zero axioms), the remainder `[propext]` or `[propext, Classical.choice, Quot.sound]` — the standard core three, used exactly where the source's own proofs invoke classical choice (fiber-criterion existence directions), never for the constructive cores.

## Corpus map and dispositions (main @ e310982)

| Source | Scope | Disposition |
|---|---|---|
| `foundations_v0` (dissolved) → `AnomalonTransfer.lean` (foundations/ root) | five starting results | EXISTING: covered by `AnomalonTransfer.lean` (uniform_iff_common, tagged_iff, pairwise, twice, add_ok/max_ok/mul_fails); our 001 re-derives the fiber criterion in report-relative form and records the correspondence |
| `foundations_v0.1.md` | foundation question doc (380 lines) | mathematical content = D4/R4/R5 → recovered in 001 |
| `foundations_v1.md` (7150 lines) | Investigations 000–005 | recovered in 000–003, 006, 007 (D1a/D1b/CM3, T3/T3b/T4/T4b/T5b/T9/R5a/F017, D5, CM_joint_nc, T13/T13R/T14, T11) |
| `foundations_v2.md` (33033 lines) | Investigations 000–017 (obstruction calculus, LGGR I–IV, CODA) | Partial: T3–T16 core in 001–003; F138–F140 finite descent in 002; F141, F332 in 002; remainder OPEN (see continuation) |
| `foundations_v3.md` (14094 lines) | F319–F374, F388–F393 | Partial: F332 in 002; F353 machinery in 000; F366 in 005; F388 in 003; F308 in 007; remainder OPEN |
| `foundations_v3.1.md` (14567 lines) | Foundations III, FL001–FL183 (learning) | Partial: FL001/002/005/015 in 000; FL020/F240 in 005; FL021/168/223 in 003; FL043/046/047 + CM-L027 in 007; remainder OPEN |
| `foundations_v4.md` (9600 lines) | FL184–FL330 (computation, quantum) | Partial: FL191/199/192/209/212 in 004/006; FL327 in 005; CHSH T11 in 006; remainder OPEN |
| `extracted_mathematics.lean` | prior 3-generation extraction, never compiled as a unit | CONSOLIDATED into 000/001 (D1, residual, R3/R4, CM family, excludedAnswer) |
| `extracted_mathematics_v0.1_and_v2.lean`, `extracted_mathematics_v1.lean` | deleted from main (were 0 bytes) | no content lost |
| `foundations_review_0.md` (77 KB, new on main) | competing UNCOMPILED recovery draft (F1–F5 files + its own ledger) from a session without toolchain access | ADJUDICATED — see below |
| `alephir_discussion.md` (516 KB, new on main) | AlephIR multi-round research: tower of self-representation, reflective collapse theorem (PROVED at source), bit-length lemmas L1–L4, evaluator-excess unboundedness (Thm 1), higher-order indistinguishability (Thm 2), uniform-error margin preservation | OPEN — inventoried; see continuation item 2 |
| `convergence_001.md` (303 KB, new on main) | quantum representation deliverables A–I: A.1 separations beneath Hilbert space (2-bit {-1,0,+1} exact arithmetic, PROVED/CHECKED), A.2 exact cohomological renormalization over Q, A.3 renormalization closure + semigroup, C.1/C.2 contraction & mass floor, D.1 no super-quadratic rank advantage, D.2 phase not forced by single-system statistics (REFUTED) | OPEN — inventoried; see continuation item 3 |

### Adjudication of `foundations_review_0.md`

The file is a parallel recovery attempt, entirely `UNCOMPILED` (its own header states no Lean execution was available). Its proposed F1–F5 files overlap heavily with the compiled 000–007 here:

| Its content | Status vs. this delivery |
|---|---|
| F1 apartness/D1a/D1b/CM1, fiber constancy, set-valued common answer, Boolean-demands-iff-injective, n-arity tower, private-witness injection, three-partition D4 | SUBSUMED (compiled): 000 (D1a/D1b/CM3), 001 (`uniform_iff_common`, `excludedAnswer` family, `minimal_certificate_private_witnesses`, `no_coarsest_adequate_report`), 003 (`all_boolean_demands_iff_injective`). Its D4 wording correction ("coarsening, not least") agrees with our formulation via `PartitionAdequate` + the coarsening clause in `no_coarsest_adequate_report`. |
| F2 warrant antitonicity/sandwich/P*,M*,N*; preimage-surjectivity iff positive preservation; pointwise-vs-observation dichotomy; relational forward transport; complete CM1 six-bridge model | PARTIALLY SUBSUMED: sandwich/P-M-N in 001 (`sandwich`, `pmn_partition`), dichotomy in 001 (`t4b_*`); transport composition and the full six-bridge CM1 model NOT here — OPEN continuation. Its P*/N* non-disjointness catch when the family `F` is empty is a genuine vacuity correction; our `pmn_partition` states the three regions for fixed `L,U` (no such trap) — compatible. |
| F3 patterns (prefix/suffix `occ`, weighted context counts, `CtxEquiv` congruence, 0101 collisions, 20/71 shape counts) | NOT SUBSUMED — OPEN continuation; depends on the `hcomp` composition hypothesis it records explicitly. |
| F4 compute/quantum (parity decision-tree lower bound, trace preservation, CHSH 17/40 table, ε=1/10 sharpness with `lamSharp`) | PARTIALLY SUBSUMED: CHSH classical bound + table in 006; the ε=1/10 TV-distance sharpness and the 16-assignment convexity/`lamSharp` construction NOT here — OPEN continuation (its cross-multiplied integer `8Λ ≤ maxD` route is core-compatible). |
| F5 authority (Lawvere/Cantor diagonal, Cayley faithful embedding, translator collapse, digest collision, law-sound-complete search over toy `Expr`, `twice`/`add`/`max`/`mul` controls) | PARTIALLY SUBSUMED: Lawvere in 007 (`fl047_lawvere` + converse counterexample); the Cayley/Yoneda-at-identity embedding and the toy `Expr` prover-calculus NOT here — OPEN continuation. |
| Its REFUTED/CORRECTED table (Inv-003 row 7b preimage example; D4 wording; T8R; DNE-qualified converse; T7 arity separation) | RECORDED: all five corrections accepted; our compiled statements are consistent with them (003 keeps the constructive forward direction of the factorization lemmas; the DNE-qualified converse appears here as the classical reverse direction with `Classical.choice` in the audit, matching its caveat). |

## Recovered results (per file; PROVED = Lean-verified here)

**000_FoundationalDistinction.lean (45 decls)** — D1a `indist_isEquivRel` (0 ax); D1b tolerance `indist_not_transitive` (0 ax); CM3 `indist_neq_identity`; FL015 `orbit_labels_equal` (0 ax); FL001 XOR shares + relay (CM-L001); FL002 witnesses; FL005/F353 `Generated2`/`Closed2` machinery + `fl005_invention_not_acquisition` (propext only).

**001_Obstruction.lean (39 decls)** — T3 asymmetry/sandwich/`obstruction_propagates` (0 ax); AB4 `empty_family_vacuous`; T3b `pmn_partition`; T4 `uniform_iff_common` (classical choice, as in source) — one criterion instantiating T9/F345/FL053/FL166; T4b three theorems; T9 `common_repair_without_unique_diagnosis` (propext); R5a excluded-answer family (0 ax); T5b `minimal_certificate_private_witnesses` (choice); D4 `no_coarsest_adequate_report` (three adequate reports, no coarsest); F017 `quantifier_order_separates`; T_qavail `uncovered_pair_defeats_policies`.

**002_Descent.lean (46 decls)** — D5/CM_pair_no_glob/FL011b 3-cycle; CM_joint_nc conservative-but-jointly-inconsistent; T13/T13R `qImage_inter_of_saturated` (0 ax), `concealment_witness` (CM_unsat), injectivity; T14 polarized images (Univ/Ex preservation + fiber-constant coincidence); F141 `composite_not_image_faithful`; F332 repair triple incompatibility + pairwise commutation; F138–F140 `descent_quantifier_separation` (moving witness `x % 2^n`, eventual separation).

**003_Representation.lean (18 decls)** — factorization lemma `factors_through_iff_kernel` (choice); FL021 `kernel_pair` (0 ax); SymbolGame correspondence `all_boolean_demands_iff_injective` re-derived; CM_op `static_quotient_update_ill_defined`; T_orbR `invariant_iff_constant_on_closure` (0 ax); FL223 `futEquiv_right_congruence` (0 ax); F372/F388 `future_observation_obstruction`.

**004_Computation.lean (13 decls)** — FL192 `fl192_trace_not_implementation`; FL209 `fl209_transport` (0 ax); FL212 `fl212_hidden_dynamics`; FL199 `Lrev_bijective` + `Lrev_learns` (reversible learning on 𝔽₂⁴).

**005_StructuralAcquisition.lean (27 decls)** — FL020 `fl020_invention_still_needed` (propext); F366 `f366_reaches_target_within_protected` + `f366_not_universally_preserved` (0 ax); FL327 `fl327_acquisition_not_monotone`; F240 `f240_negation_not_generated` (two-evaluation certificate).

**006_QuantumRepresentation.lean (10 decls)** — T11 `chsh_classical_bound` (16-case |S| ≤ 2) + `chsh_table_exceeds_classical` (×40 integer table, S = 112 > 80); FL191 `fl191_z_indistinguishable` / `fl191_hadamard_separates` (integer qubit slice).

**007_AuthorityAndSelfReference.lean (15 decls)** — FL043 `fl043_diagonal` (0 ax, constructive); FL047 `fl047_lawvere` (weak point-surjectivity ⟹ fixed point); CM-L027 `fl047_converse_fails` (monotone two-point chain); FL046 `fl046_no_downstream_repair` (0 ax); F308 `polarity_galois` / `polarity_extensive` / `polarity_wextensive` / `polarity_antitone` / `polarity_triple` (0 ax, constructive closure operator).

## Counts

Recovered declarations: **213** across 8 files, all compiling. Audited theorems (via `#print axioms`): 57. REFUTED-as-stated and CORRECTED items are formalized in corrected form (FL015 replacing FL002's withdrawn claim; T12R-style empty-domain safety absorbed into statements; F372 corrected-carrier context noted at F388). No result was formalized with a weakened conclusion; no vacuous statements.

## Existing Aleph correspondence (dedup; none re-proved)

- `FiberConstant` family: `fm/lean/Aleph/0.4.4.0.72.ListedHistorySummary.lean`, `fm/lean/Aleph/WitnessedDifference/Descent.lean`, `ComponentReports.lean` (7+ owners) — our `Accept`/fiber criterion is the set-valued generalization.
- `all_boolean_demands_iff_injective`, `unique_realized_decoder_iff`: `SymbolGame.lean` (via `.lean-condense` candidates) and AlephCore — re-derived in 003 as a corollary of the factorization lemma for self-containment.
- Apartness vocabulary: `fm/lean/Aleph/0.0.1.2.0.Apartness.lean` — 000 keeps a minimal local fragment (documented, no import).
- MarkedPartition/coarsest quotient: `fm/lean/Aleph/0.8.1.0.9.MarkedPartition.lean` — D4 is the complementary non-existence result.
- `AnomalonTransfer.lean` (foundations root): `uniform_iff_common` etc. — recorded; 001's `uniform_iff_common` is the report-relative set-valued form.

## Corrections preserved

FL002 automorphism claim → withdrawn, FL015 orbit statement (000). T12 empty-domain → coverage side-conditions (001 docstring). CM6/min-six-way → weakened forms noted. T8 → superseded by T8R antichain (noted in 001 comments). Canonical increment claim → refuted by F337 four-state countermodel (source-verified; formalization = continuation). FL202 quantum criterion → corrected FL217/218 (documented in 006 docstring; formalization = continuation). FL283 algebraic error → verbatim identity correction documented (formalization = continuation). From `foundations_review_0.md`: Inv-003 row-7b preimage example REFUTED (split-pieces vs preimages), D4 "least" wording CORRECTED to coarsening — both adjudicated above.

## Continuation point (exact)

1. **High-value OPEN targets in priority order** (per-result line references live in the five section inventories produced during the reading passes):
   (a) F305/F306 monotone acquisition = hitting-set duality + CEGAR (v2 tail, lines ~28800–30355);
   (b) F313–F316 protected reachability certificates, cuts, adversarial games (v3, lines ~338–634);
   (c) `foundations_review_0.md` unique content: F3 patterns calculus (with its explicit `hcomp` hypothesis), F2 §G complete CM1 six-bridge model, F4 ε=1/10 sharpness via integer `8Λ ≤ maxD` + `lamSharp`, F5 Cayley faithful embedding and toy-`Expr` law-prover calculus;
   (d) FL33/FL64/FL76 equality-interface/Ferrers/coloring cluster (v3.1);
   (e) T11 full convexity no-local-joint argument + FL217/218 (v4);
   (f) F445 knowledge lattice, FL049 diagonal tower, T_db pseudometric closure over ℚ, balanced ternary W_N injectivity, F337 canonical-increment countermodel, T_lggr pass-count bounds.
2. **`alephir_discussion.md` (new corpus)**: read in full; prime candidates are the reflective-collapse theorem (line ~1163, PROVED at source), Lemma 1–4 bit-length/K_{E_0} bounds (lines ~1853–1877, finite but needing expression-length encodings), Theorem 1 evaluator-excess unboundedness (line ~2342), Theorem 2 higher-order indistinguishability (line ~3193), and the uniform-error margin theorem (line ~4865).
3. **`convergence_001.md` (new corpus)**: read in full; prime candidates are Theorem A.1 (2-bit {-1,0,+1} PSD-vs-simplex separation, exact arithmetic, PROVED/CHECKED — core-formalizable), A.2/A.3 renormalization closure identities over ℚ, C.1/C.2 contraction bounds, D.1/D.2 rank and phase results (D.2 is a REFUTED claim — preserve as refutation).
4. After (1)–(3): extend `recovered_mathematics/` with 008+ files, update this ledger, convert the draft PR to ready.

Note: main has since advanced past `e310982`; a parallel recovery (files 001–010 + JSONL ledger) now lives on main under the same directory. This delivery's numbering (000–007) does not collide by filename; on merge, coordinate numbering and dedup against the parallel set as part of the continuation.

AuthorityEffect: None.
