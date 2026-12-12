# Omega Codex Cosmos Atlas: From `U0` Ground and Primitive Difference to the Witnessed Difference Programme

**AuthorityEffect:** None.
**Status:** Steady-State Unified Manuscript (post-cutover recomposition; Chunks 0–6 merged and legacy subtrees retired with SHA-1 pin at `10f3346a48`).
**Baseline Revision:** `origin/main` at `10f3346a48` (retired baseline in [docs/provenance_crosswalk.tsv](docs/provenance_crosswalk.tsv)); steady-state cutover executed off `d0dd225b6e`.
**Pinned Lean Toolchain:** `leanprover/lean4:v4.33.0` (`Init`-only; checked identically under `v4.33.0` and `v4.35.0` with `-DwarningAsError=true`).

**Canonical Reading Path:** [Cosmos Index](../README.md) · Level `ANA-003` · Previous: [`ANA-002-MSSN`](../ANA-002-MSSN/paper.md) · Next: [`ANA-004-WDP`](../ANA-004-WDP/README.md) · Ledger: [`claim_ledger.md`](claim_ledger.md) · Aleph register: [`../CANONICAL_ALEPH_ALIGNMENT.md`](../CANONICAL_ALEPH_ALIGNMENT.md)

Reading order is not a proof dependency. `fm/lean/Aleph` owns reusable mathematics. This manuscript explains a historical GenesisAtlas package. The historical 255 theorems and 48 claim rows are not automatic Aleph owners.

---

## Abstract

This document recomposes the Omega Codex Genesis arc — from pre-differential ground `U0` and Primitive Difference `(X, D, Z)` through Pre-Genesis report fibers, endpoint-marking separation (`markedAlpha`/`markedOmega`), `S(n)` / `MSS-N` witness towers, Finite Obstruction Calculus, Signed Bell bounds, and Authorization Incompleteness into the typed handoff boundary of the Witnessed Difference Programme (`06_wdp` / [`ANA-004-WDP`](../ANA-004-WDP/README.md)). Every result carries force only on its explicitly declared `Terms` (`holds_on` / `supplies_terms`), separates formal distinction, structural obstruction, operational specification, and performed witnessing, and states **(task, comparison class, cost measure)** on every minimum or lower bound.

**Cosmos Slot & Active Foundation vs. Deferred Scope:** Within the reconciled Cosmos ladder, this steady-state 8-chapter package occupies **`ANA-003-GEN`**, sitting downstream of [`ANA-000-PREGEN`](../ANA-000-PREGEN/paper.md), [`ANA-001-SN`](../ANA-001-SN/paper.md) (`S(n)`), and [`ANA-002-MSSN`](../ANA-002-MSSN/paper.md) (`MSS-N`), and handing off directly to [`ANA-004-WDP`](../ANA-004-WDP/README.md). Internally, Chapters 1–3 form the active core foundation (conditional boundary lemmas, report obstruction, `S(n)` / `MSS-N` stage machinery, and the conditional finite-capacity appendix), while Chapters 4–8 compile cleanly in-tree and remain deferred from the active core foundation (none is required to compile Chapters 1–3; this is a scope boundary, not a dismissal of the deferred mathematics). Working distinction: **`MSS-N`** names the external 101-row system of grammars, horizons, and specifications (`ANA-002-MSSN`), whereas **`S(n)`** names the stage sequence (`ANA-001-SN`); that bridge (`TFQ-0514` / `glyphSpellingBridge`) stays explicitly `OPEN`. Chapters 1-3 active in the historical GenesisAtlas package are the former active core. Chapters 4-8 deferred there remain deferred. The count of 255 public theorems is a historical receipt for that package, not a transfer of ownership into Aleph. Where an Aleph declaration matches a narrow statement, the crosswalk names it. Where it does not, the row is `HISTORICAL`, `NOT_PORTED`, `REFUTED`, or `OPEN`. Inherited open obligations stay `OPEN` in [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md) and [claim_ledger.md](claim_ledger.md). The WDP frontier, including `GCA-C8-06`, stays open. Refutations, including `MSS-2 = S(2)` and the rejected Postnikov identification, stay refuted.

---

## Executive Architecture Map (Active Core Ch. 1–3; Deferred Scope Ch. 4–8)

| Chapter | Title & Scope | Chunk | Status |
| --- | --- | --- | --- |
| **Chapter 1** | Containerless Ground, `U0` Cut & Primitive Difference `(X, D, Z)` (`GCA-C1-01..06`) | `Chunk 1` | `ACTIVE_CORE` ([Ch01_GroundAndDiff.lean](lean4/GenesisAtlas/Ch01_GroundAndDiff.lean)) |
| **Chapter 2** | Pre-Genesis Report Fibers, Homology & Endpoint-Marking Separation (`GCA-C2-01..06`) | `Chunk 1` | `ACTIVE_CORE` ([Ch02_FibersAndU1.lean](lean4/GenesisAtlas/Ch02_FibersAndU1.lean)) |
| **Chapter 3** | `S(n)` Witness Tower, `MSS-N` Grammar & Conditional Capacity (`GCA-C3-01..06`) | `Chunk 2` | `ACTIVE_CORE` ([Ch03_SnMssnCapacity.lean](lean4/GenesisAtlas/Ch03_SnMssnCapacity.lean)) |
| **Chapter 4** | Dynamic Horizon, One-Copy Complementarity & Endogenous Self-Improvement (`GCA-C4-01..06`) | `Chunk 2` | `DEFERRED_SCOPE` ([Ch04_HorizonAndEndogenous.lean](lean4/GenesisAtlas/Ch04_HorizonAndEndogenous.lean)) |
| **Chapter 5** | Finite Obstruction Calculus, Multi-Observer Gluing & Cyclic Monodromy (`GCA-C5-01..06`) | `Chunk 3` | `DEFERRED_SCOPE` ([Ch05_ObstructionAndGluing.lean](lean4/GenesisAtlas/Ch05_ObstructionAndGluing.lean)) |
| **Chapter 6** | Signed Bell Reconstructions & Negative-Mass Bounds (`GCA-C6-01..06`) | `Chunk 3` | `DEFERRED_SCOPE` ([Ch06_SignedBell.lean](lean4/GenesisAtlas/Ch06_SignedBell.lean)) |
| **Chapter 7** | Authorization Incompleteness, Capability Triad & Open-Terms Depth (`GCA-C7-01..06`) | `Chunk 4` | `DEFERRED_SCOPE` ([Ch07_AuthTriadOpenTerms.lean](lean4/GenesisAtlas/Ch07_AuthTriadOpenTerms.lean)) |
| **Chapter 8** | Direct Typed Handoff into Witnessed Difference Programme (`06_wdp`) (`GCA-C8-01..06`) | `Chunk 4` | `DEFERRED_SCOPE` ([Ch08_WdpInterface.lean](lean4/GenesisAtlas/Ch08_WdpInterface.lean)) |

---

## Cosmos Reading Path Transitions, Unified Running Pair `(x, y)`, and Disposition Matrix

### Stepwise Chapter Transitions (`Terms` at First Need)

| Transition | (1) Old Report | (2) Failed Demand | (3) Counterexample Exposing Failure | (4) Proposed Change (`Terms` at First Need) | (5) Argument That the Change Works |
| --- | --- | --- | --- | --- | --- |
| **Ch. 1 (`<>` -> `(X, D, Z)` & `D2`/`S2`)** | Raw `<>` (`parseMark`), or reflexive/symmetric `Z(D x y)` without transitivity or `Irrefl`. | Inhabit endpoints, derive `x = y` from `Z(D x y)`, quotient `G3`/`nearCm` (`10, 11, 12` cm), or treat `D2` and `S2` as isomorphic. | `bare_literal_no_carrier_element`; `sameness_does_not_entail_eq`; `0/27` quotient maps on `G3`; `S2_aut_swap` vs `D2_aut_rigid`; `missed_right_switch`. | **First-need `Terms`:** `HostInput α` (`declaredCarrier a`), `(X, D, Z)` + local diagonal zero, `Irrefl r`, and pointed endpoints `(D2)`. | `noSameness_ne_local` and `irrefl_witness_ne` isolate exactly what diagonal zero and `Irrefl` buy without inflating `<>` or `U0` quiet `"I am"` (`OPEN`). |
| **Ch. 2 (`Report` Fibers -> `R2L` `(2, 1)` & `BypassContact`)** | Coarsened report (`markCount`), `R2L` with `0` or `1` edit item, or `OrbitCovered` grip alone. | Decode `fst` on `Bool × Bool`, separate `(0, 1)` on `R2L` in `<= 1` item, conflate `markedAlpha`/`markedOmega` with `U_0 -> U_1` or `(3, 2)` exchange, or warrant `Answered` from `OrbitCovered`. | `first_lost` (`(true, false)` vs `(false, true)`); `cost1_insufficient_R2L`; `uniform_rule_erases_separation`; `tapped`, `cueStroke`, `replay`, `disjoint` (`orbit_coverage_does_not_entail_answered`). | **First-need `Terms`:** `FactorsOnImage` / `[DecidableEq V]` on `Fin n`, 2-item `(mu1, aritySum)` `(2, 1)` on `R2L`, and `ContactHistory` (`bypassReported`, `namedPeer`, `currentSample`, `releasedByChoice`). | `finite_fiber_constant_factors` replaces `Classical.choice` extraction constructively; `mu2_unary_unique_R2L` and `warrants_answered_iff` give exact necessary/sufficient criteria. |
| **Ch. 3 (`S(n)` / `MSS-N` Capacity & Tower Fences)** | `UnrepairedCarrier`, arbitrary `glyphCount`, `Postnikov` / `SnCarrier` claims, or `.openStatus` `ImportBox`. | Lift with `repCompat` intact, derive positive glyph bounds without `HasCapacity`, or treat `WitnessTower` as forced progress. | `repCompat_blocks_obstruction_resolution`; `zero_glyph_stage_resolves_bool_identity`; `blind_tower_never_resolves`; `postnikov_preserves_pi0_refutes_sn_tower`; `mss2_ne_s2_base`. | **First-need `Terms`:** `HasCapacity cap`, `LawfulLift` (`zeroCost_surj`, `retract_off_image_none`), `EvolutionStep` (`eliminate | minimalLift | stuck`), and `Resolves need S'`. | `minimalLift_cost_unique` and `capacity_lower_bound_of_resolves` establish exact bounds while fencing `glyphCount` spelling (`glyphSpellingBridge`) and folding (`OPEN`). |
| **Ch. 4 (Horizon, Disturbance & Endogenous Calibration)** | Depth-`<= T` `SameReportTree`, one-copy `compSys`/`disturbSys`, `NoBuildAction`, or `echoRep` pooling. | Predict next state statically, solve `horizonSys T` at depth `<= T`, recover XOR from one copy, or recover `targetB`/`s.2` internally. | `strict_horizon_separation`; `no_adaptive_strategy_recovers_both_complementary_bits`; `disturb_no_xor_recovery`; `structural_limit_B_survives_all_self_improvement`; `mirror_pooling_cannot_recover_handedness`. | **First-need `Terms`:** Depth `T + 1` (`AdaptiveStrategy`), multi-copy/non-erasing channel, `buildInstrument` for `targetA`, and transverse `asymRep` for `MirrorState`. | Separates what internal calibration can unlock (`targetA`) from structural limits requiring external channels (`targetB`, `asymRep`). |
| **Ch. 5–6 (FOC Gluing, Monodromy & Signed Bell)** | Local edge/pairwise consistency, `ViewConflict` with `2` tags, `twistedBundle`, or nonnegative CHSH tables. | Glue globally without `NoDrift` / cochain exactness, solve `(2, 2, 2)` by `d_0 g`, or realize PR-box `(M, M, M, -M)` with nonnegative weights. | `triangle_local_edges_valid_but_no_global_2coloring`; `sender_view_k2_needs_three_tags`; `triple_monodromy_no_inhabited_carrier`; `int_cycle3_222_not_coboundary`; `pr_box_no_global_distribution`. | **First-need `Terms`:** Mutual `Coherent` partial translations, `NoDrift T`, `cycle3Delta`, signed mass `v : Assign -> Int` (task `(W, W, W, -W)`, class signed maps, cost negative mass `N`). | `faithful_iff_noDrift` and `pr_box_signed_negative_mass_lower_bound` (`W <= 2*N`, attained by `codexSignedPR` at `W = 16, N = 8`) give sharp algebraic criteria while keeping Hilbert/Tsirelson attainment `OPEN`. |
| **Ch. 7–8 (Auth Incompleteness & WDP Handoff)** | `selfReceipt` (`Unit`), insufficient `(n, gate, slots, t)`, open address protocols, unanchored `verify`, or `TFQ-0570` constant-true digests. | Authorize from verification alone, bypass `(3, true, 2, 1)` agent limits, certify exhaustion without depth bound `D`, or conflate digest equality with jurisdiction. | `self_receipt_blocks_authorization`; `agent_replay_no_grant`; `witness_cannot_certify_exhaustion`; `know_without_certify_gap`; `action_coupled_self_certification_blocked`; `receipt_verification_independent_of_jurisdiction`. | **First-need `Terms`:** `AuthorizationTerminal`, `(2 < n, gate, 2 <= slots, 1 <= t)`, cutoff `D`, `anchoredCheck`, 5-tuple `AuthorityPacket`, and linear covering `L <= N*(2*eps)` (`TFQ-0581`). | Cleanly hands off finite `MooreMachine` (`WD2`), `GEN-WDP-73` (`29,771`), `TFQ-0581`, `TFQ-0555`, and the `13` `.openObligation` frontier items directly to [`ANA-004-WDP`](../ANA-004-WDP/README.md). |

### Unified Running Discriminating Example `(x, y)` in Genesis

Carrying the single running pair `(x, y)` from [`ANA-000-PREGEN`](../ANA-000-PREGEN/paper.md), [`ANA-001-SN`](../ANA-001-SN/paper.md), and [`ANA-002-MSSN`](../ANA-002-MSSN/paper.md) through `ANA-003-GEN`:
- **History Encoding:** `x` maps to `hist_x` (retaining datum `"a"`) and `y` maps to `hist_y` (datum `"a"` forgotten/absent). Under collapsed `Report::Forgotten`, both produce `R(x) = R(y)`, while `ProtectedQuestion::HasDatum("a")` requires `A(x) = true != false = A(y)` — blocked by `no_decoder_of_collision` (`Ch02`) and `unfactored_report_splits_r0` (`Ch08`) until a fact-preserving report column is supplied (`finite_fiber_constant_factors`, `factored_report_preserves_related`).
- **Gluing & Authorization:** Embedding `(x, y)` into multi-observer overlaps (`Ch05`) shows pairwise agreement can fail global gluing (`twisted_no_faithful_carrier`, `int_cycle3_222_not_coboundary`), and feeding the collision or an unanchored `w.1` into `Ch07` blocks total authorization (`split_fiber_blocks_total_authorization`, `know_without_certify_gap`) and separates witness status from standing (`four_step_authority_refusal_chain` in `Ch08`), handing `(x, y)` directly to WDP's `C^0` anchor, `DER-52` presheaf, `Layer8Fda`, and source-bound replay in [`ANA-004-WDP`](../ANA-004-WDP/README.md).

### Disposition Summary (`Preserved`, `Qualified`, `Refuted`, `Open`)

- **Preserved:** All `255` compiled Lean `4.33.0` theorems (`Ch01`–`Ch08`, `0 sorry`, `0 Classical.choice`, `0` custom axioms) and `16` Python chunk controls; `four_step_authority_refusal_chain`; `pr_box_signed_negative_mass_tight`; `exact` `TFQ-0581` linear bound `L <= N*(2*eps)`.
- **Qualified:** `DER-04` (`MirrorNonIdentification`: compares two supplied models, one referent or two; does not construct external observation, per [`GENESIS.md`](../../../../experiments/0_u0_u1_genesis_results/GENESIS.md)); `markedAlpha`/`markedOmega` (`Ch02`: two marked alternatives of `R2L`, not foundational `U_0 -> U_1`); `NonZeroHomology1` (`Ch02`: function-diagram predicate only); `glyphCount` & `WitnessTower` (`Ch03`: declared accounting without spelling/progress bridge).
- **Refuted:** `TFQ-0520` (`postnikov_preserves_pi0_refutes_sn_tower`), `MSS-2 = S(2)` (`mss2_ne_s2_base`), `SnCarrier` table formula (`table_ne_base_stage_zero`), unrestricted 3-point quotienting (`non_transitive_blocks_quotient`), `TFQ-0581` quadratic/ceiling claims, and withdrawn items in [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md) Table A.
- **Open:** All `13` typed `.openObligation` frontier items (`owe05`, `glyphSpellingBridge`, `seeds15Partial`, `genWdpO01..O05`, `owe06Window`, `owe4264`, `tfq0330`, `owe350`, `r7Img10`) plus the `ANA-000` admission/folding contract and Hilbert/Tsirelson attainment in Chapter 6.

---

## Chapter 1 — The Containerless Ground, `U0` Cut & Primitive Difference `(X, D, Z)`

Chapter 1 separates raw byte ingress (`<>`), relational comparison `(X, D, Z)`, quotient obstruction under non-transitivity, minimal pointed irreflexivity (`D2` vs. `S2`), and the prose-only `U0` origin boundary. Formal claims compile in [lean4/GenesisAtlas/Ch01_GroundAndDiff.lean](lean4/GenesisAtlas/Ch01_GroundAndDiff.lean) (`33` public theorems, `0 sorry`, `0` custom `axiom` declarations, `0 Classical.choice`), paired with finite Python controls in [code/controls/chunk1_rungs01_controls.py](code/controls/chunk1_rungs01_controls.py).

### 1.1 `<>` Byte Ingress vs. Four-State Grammar (`GCA-C1-01`)

- **`Claim ID` & `Status`:** `GCA-C1-01` — `DERIVED_CONSTRUCTIVE` (four-state separation); `OWE-05` carrier-floor converse stays `OPEN`.
- **`Holds On (Terms)`:** The caller supplies `HostInput α`. Its constructors are `missing`, `emptyWord`, `literalMark`, and `declaredCarrier a`. Only the last supplies a value of type `α`.
- **`Lean / Code Receipt`:** [Ch01_GroundAndDiff.lean](lean4/GenesisAtlas/Ch01_GroundAndDiff.lean) — `missing_ne_emptyWord` (`[]`), `literalMark_ne_emptyWord` (`[]`), `bare_literal_no_carrier_element` (`[]`); Python witness in [test_chunk1_rungs01.py](code/tests/test_chunk1_rungs01.py) (`test_angle_bracket_four_states_separate`).
- **`Obstructed Inference / Countermodel`:** Reading raw `<>` bytes as automatically inhabiting a pair or occurrence carrier is blocked; `parse_angle_bracket_four_states("<>")` returns `("literal_mark", ())` with an empty occurrence tuple.
- **`Provenance & Boundary Link`:** Reconstructs `WDP-P000-001` / `CLAIM-MSSN-001` / `PGM-001` and respects the active `OWE-05` (`inscription_underdetermines_floor`) fence in [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md).

`parseMark` assigns a separate token to each constructor. The literal yields `markPacket`. The theorem `bare_literal_no_carrier_element` pairs that equation with the fact that any two values of `Unit` are equal. The Python parser checks the raw-string interface.

### 1.2 Local Relational `(X, D, Z)` Vocabulary (`GCA-C1-02`)

- **`Claim ID` & `Status`:** `GCA-C1-02` — `DERIVED_CONSTRUCTIVE` (conditional boundary lemmas; ANA-000 μ/κ admission/folding contract stays `OPEN`).
- **`Holds On (Terms)`:** Parties supply `(X : Type)`, difference map `D : X -> X -> R`, zero predicate `Z : R -> Prop` (a predicate, not an erasing operation), and an offer predicate `against : X → Prop` for `Somethingness` and `Nothingness`. The separation lemma requires diagonal zero at the named endpoint `x`.
- **`Lean / Code Receipt`:** [Ch01_GroundAndDiff.lean](lean4/GenesisAtlas/Ch01_GroundAndDiff.lean) — `noSameness_ne_local` (`[]`), `unadmitted_input_comparable` (`[]`), `singleton_nonzero_self` (`[propext]`), `sameness_does_not_entail_eq` (`[]`), `distinct_results_can_count_as_nothing` (`[]`), `empty_offer_yields_neither` (`[]`), `alternatives_change_verdict` (`[propext]`), `nothingness_pairwise_of_symm_trans` (`[]`), `nothingness_iff_no_somethingness_of_stable` (`[]`).
- **`Obstructed Inference / Countermodel`:**
  1. Dropping diagonal zero leaves non-sameness without `x ≠ y` (`singleton_nonzero_self`).
  2. Diagonal zero at `x` gives `¬ Sameness D Z x y → x ≠ y` (`noSameness_ne_local`). The Boolean example `sameness_does_not_entail_eq` gives distinct endpoints that count as the same.
  3. Empty `against` yields neither `Nothingness` nor `Somethingness` (`empty_offer_yields_neither`); the reverse implication uses an inhabited offer and double-negation stability to derive `Nothingness` from `¬ Somethingness` (`nothingness_iff_no_somethingness_of_stable`).
  4. `(X, D, Z)` carries no built-in admission gate (`unadmitted_input_comparable` separates `HostInput.missing` from `HostInput.declaredCarrier ()`): these results are conditional boundary lemmas proved after the host supplies types, functions, logic, equality, and comparison data, not derived from `<>`. The ANA-000 μ/κ admission-and-folding contract stays `OPEN`.
- **`Provenance & Boundary Link`:** Mirrors active `fm/lean/DifferenceVocabulary.lean` and Tables B & E of [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md).

Keeping the zero predicate `Z : R -> Prop` explicit isolates what sameness does and does not license. Even under diagonal zero, symmetry, and transitivity of `Sameness`, raw values `D x y` can still differ (`distinct_results_can_count_as_nothing`), and the offer predicate controls whether `Nothingness` or `Somethingness` holds at the same point (`alternatives_change_verdict`).

### 1.3 Non-Transitive Indiscernibility & Black-Wall Five-Mode Boundary (`GCA-C1-03`)

- **`Claim ID` & `Status`:** `GCA-C1-03` — `STRUCTURAL_OBSTRUCTION` & `FINITE_CONTROL`.
- **`Holds On (Terms)`:** Finite 3-point indiscernibility models (`G3` / `ind3` and tolerance measurement `nearCm` at `10, 11, 12` cm with tolerance `1`), switch-pair product `(Bool × Bool)` (the projections `Prod.fst` and `Prod.snd`), and Q12 update `g = (0, 2, 1)`.
- **`Lean / Code Receipt`:** [Ch01_GroundAndDiff.lean](lean4/GenesisAtlas/Ch01_GroundAndDiff.lean) — `ind3_refl`, `ind3_symm`, `ind3_not_trans`, `non_transitive_blocks_quotient`, `nearCm_refl`, `nearCm_symm`, `nearCm_not_trans`, `nearCm_blocks_label_quotient`, `horizontal_sameness_independent_of_target`, `fixed_input_zero_can_separate_alternatives` (all `[propext]`), `missed_right_switch` (`[]`); Python finite checks in [test_chunk1_rungs01.py](code/tests/test_chunk1_rungs01.py) (`test_non_transitive_quotients_blocked_and_mutation_restores`, `test_grok_l6_map_invalidation_exact_six_of_twenty_seven`).
- **`Obstructed Inference / Countermodel`:**
  1. Single-label quotienting fails on reflexive symmetric non-transitive relations: `non_transitive_blocks_quotient` and `nearCm_blocks_label_quotient` rule out any exact quotient map (`0` of `27` maps in `Fin 3 → Fin 3` pass in Python; mutating tolerance to `2` cm restores `3` valid maps).
  2. Drop transitivity in `nothingness_pairwise_of_symm_trans` and `fixed_input_zero_can_separate_alternatives` holds `Nothingness` at `2` against `[0, 1]` while `0` and `1` stay `NoSameness`.
  3. On `Bool × Bool`, `(false, false)` and `(false, true)` match under `Prod.fst` while differing under `Prod.snd` (`missed_right_switch`).
  4. On Q12 (`g = (0, 2, 1)`), the coarse map `(0, 0, 1)` separates `(1, 2)` yet breaks `g`-congruence on `(0, 1)`; exhaustive search finds `6` of `27` maps satisfying both conditions, all `6` bijective.
- **`Provenance & Boundary Link`:** Reconstructs Grok Pass `grok_passes_0-4_results.md` §1 Five-Mode Black-Wall Audit, Q12/sandcastle (`L6`), and `Rhythm` controls without adding any carrier not supplied by `Terms`.

### 1.4 Minimal Self-Contained Irreflexivity & Quotient vs. Pair Separation (`GCA-C1-04`)

- **`Claim ID` & `Status`:** `GCA-C1-04` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Supply a relation `r : X → X → Prop`, an edge `r a b`, and `Irrefl r` to derive `a ≠ b`. The one-point factorization result takes just `a b : X`.
- **`Lean / Code Receipt`:** [Ch01_GroundAndDiff.lean](lean4/GenesisAtlas/Ch01_GroundAndDiff.lean) — `irrefl_witness_ne` (`[]`), `selfdiff_consistent` (`[]`), `symm_selfdiff_consistent` (`[]`), `meta_diff_without_assertion` (`[]`), `factors_through_point_iff` (`[]`), `no_witness_on_subsingleton` (`[]`).
- **`Obstructed Inference / Countermodel`:** Self-difference (`selfdiff_consistent`, `symm_selfdiff_consistent`) stays inhabited until `Irrefl` is explicitly supplied (`irrefl_witness_ne`); subsingletons admit no irreflexive witness (`no_witness_on_subsingleton`); one map `p : Unit → X` takes its sole argument to both `a` and `b` exactly when `a = b` (`factors_through_point_iff`).
- **`Provenance & Boundary Link`:** Reconstructs `003_u1_genesis/lean4/Derivation/PrimDiff.lean` (`no_witness_on_subsingleton`, `factors_through_point_iff`).

### 1.5 `D2` Initial Pointed Pairs vs. `S2` $C_2$-Torsor Symmetry & Local Refusal (`GCA-C1-05`)

- **`Claim ID` & `Status`:** `GCA-C1-05` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Symmetric `Bool` apartness (`S2`) vs. distinguished ordered pair `(D2)` with base/target roles fixed by the endpoint equations in `D2_unique_morphism`.
- **`Lean / Code Receipt`:** [Ch01_GroundAndDiff.lean](lean4/GenesisAtlas/Ch01_GroundAndDiff.lean) — `D2_aut_rigid` (`[]`), `S2_aut_swap` (`[propext]`), `D2_unique_morphism` (`[]`), `local_refusal_without_global_irrefl` (`[]`).
- **`Obstructed Inference / Countermodel`:** Treating `D2` and `S2` as isomorphic objects fails: `S2` admits a nontrivial swap automorphism (`S2_aut_swap`), whereas `D2` forces every endomorphism to be the identity (`D2_aut_rigid`, `D2_unique_morphism`). Separately, the Boolean relation `R x y := y = true` refuses `(false, false)` and accepts both `(false, true)` and `(true, true)` (`local_refusal_without_global_irrefl`).
- **`Provenance & Boundary Link`:** Reconstructs `PrimDiff.lean` (`D2_initial_pointed`) and `FourStartingPoints.lean` (`ne_of_local_refusal`).

### 1.6 `U0` Quiet `"I am"` Boundary & Decision-Memory Census (`GCA-C1-06`)

- **`Claim ID` & `Status`:** `GCA-C1-06` — `FINITE_CONTROL` (decision-memory census) + `OPEN` (phenomenological origin / quiet `"I am"`).
- **`Holds On (Terms)`:** Committed artifacts [receipt.json](docs/u0_decision_memory/receipt.json) (`15` prior histories) and [reference_review.json](docs/u0_decision_memory/reference_review.json) (`wrong_reference` added, `16` total), classifying write effects by `effect ∈ {"APPLIED", "ACK_MISSING"}`.
- **`Lean / Code Receipt`:** Python census [chunk1_rungs01_controls.py](code/controls/chunk1_rungs01_controls.py) `check_u0_decision_memory_census` verified by [test_chunk1_rungs01.py](code/tests/test_chunk1_rungs01.py) (`test_u0_decision_memory_real_census_and_sensitivity`): `16` histories total, `13` `"Verified"`, `4` Verified writes (`concern_only`, `current`, `liv_reendorses`, `missing_ack`), `9` Verified non-writes (`question_revision` stays `REVISION_REQUIRED`), yielding `36` unordered disagreeing Verified pairs (`4 × 9`).
- **`Obstructed Inference / Countermodel`:** Reclassifying `ACK_MISSING` drops Verified writes to `3` and disagreeing pairs to `30` (`test_u0_decision_memory_real_census_and_sensitivity`). Separately, writing `0` already adds a comparison, so any formal cut inside unwritten awareness (`U0` quiet `"I am"`) oversteps this formal layer and remains `OPEN`.
- **`Provenance & Boundary Link`:** Reconciles Grok Pass `grok_passes_0-4_results.md` §2 Pass 1 (`Decision memory census` and `Quiet "I am"` rows) directly against on-disk JSON bytes.

---

## Chapter 2 — Pre-Genesis Report Fibers, Function-Diagram Retraction & Endpoint-Marking Separation

Chapter 2 formalizes when an answer descends through a report (`FactorsOnImage`), replaces historical `Classical.choice` extraction on finite domains with constructive search, records the function-diagram `ChainComplex1` retraction results alongside an explicit fence blocking `NonZeroHomology1` from being read as ordinary nonzero homology, establishes the constructive cost-2 unary item minimum `(2, 1)` on the 5-field `(D, F, I, U, Q)` endpoint-marking regime (`markedAlpha` / `markedOmega`), separates asymmetric `(2, 1)` from symmetric `(3, 2)` exchange, and pins `BypassContact` occasion-bound warranting. All `35` Lean theorems live in [lean4/GenesisAtlas/Ch02_FibersAndU1.lean](lean4/GenesisAtlas/Ch02_FibersAndU1.lean) with zero `Classical.choice` and zero `sorry`.

### 2.1 Report Fibers, Collisions & Choice-Free Finite Factorization (`GCA-C2-01`)

- **`Claim ID` & `Status`:** `GCA-C2-01` — `DERIVED_CONSTRUCTIVE` (with explicit historical `Classical.choice` note).
- **`Holds On (Terms)`:** Arbitrary `report : H -> V` and `answer : H -> S` for forward uniqueness and collision refutation; finite indexed domain `Fin n` with `[DecidableEq V]` for constructive factorization (`finite_fiber_constant_factors`).
- **`Lean / Code Receipt`:** [Ch02_FibersAndU1.lean](lean4/GenesisAtlas/Ch02_FibersAndU1.lean) — `factors_implies_fiber_constant` (`[]`), `no_decoder_of_collision` (`[]`), `history_factor_unique` (`[Quot.sound]`), `factor_not_unique_off_image` (`[]`), `findRepPair_complete` (`[propext]`), `evalFromRep_some` (`[]`), `finite_fiber_constant_factors` (`[propext]`), `first_lost` (`[]`), `doubled_descends` (`[]`); Python finite test `test_finite_fiber_factorization_and_collision` in [test_chunk1_rungs01.py](code/tests/test_chunk1_rungs01.py).
- **`Obstructed Inference / Countermodel`:**
  1. Legacy `GenesisPaper.history_report_criterion` and `PreMssn.history_report_criterion` used `[Classical.choice]` to invert general `report : H -> V`; on finite `Fin n` domains `[DecidableEq V]`, `findRepPair` constructs `evalFiniteFactor` without `Classical.choice`.
  2. Off the realized `ReportImage report`, extensions are unconstrained (`factor_not_unique_off_image`).
  3. On `Bool × Bool` with `markCount`, slips `(true, false)` and `(false, true)` share `markCount = 1` while differing on `.fst`, blocking every total decoder (`first_lost`), whereas `2 * markCount` stays fiber-constant and descends constructively (`doubled_descends`).
- **`Provenance & Boundary Link`:** Reconstructs `WDP-P000-004`, `WDP-P000-005`, `WDP-P001-018` (`001_pregenesis_mssn/lean4/Paper.lean`), and Table D of [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md).

### 2.2 Pre-Genesis 1-Complex Chain Retraction vs. Attachment Erasure (`GCA-C2-02`)

- **`Claim ID` & `Status`:** `GCA-C2-02` — `DERIVED_CONSTRUCTIVE` (function-diagram results only; fenced against ordinary nonzero-homology reading).
- **`Holds On (Terms)`:** Two `ChainComplex1` records have maps `d2` and `d1` with `d1 (d2 b) = zero0` (types and functions only, without additive chain-group structure). Both maps in `ChainRetraction1` commute with the boundaries and preserve the specified zeros. Their composite is the identity in degree one.
- **`Lean / Code Receipt`:** [Ch02_FibersAndU1.lean](lean4/GenesisAtlas/Ch02_FibersAndU1.lean) — `retraction_injective_on_cycles` (`[]`), `retraction_preserves_nonzero_homology` (`[]`), `attachment_kills_cycle_keeping_names` (`[]`), `zero_is_nonzero_homology_on_open_loop` (`[]`).
- **`Obstructed Inference / Countermodel`:** A degree-one cycle outside the image of `d2` retains that property under inclusion. In `openLoopComplex`, degree two is `Empty`. In `filledLoopComplex`, degree two is `Int` and `d2` is the identity, making `1` a boundary. **Interpretation fence:** because `ChainComplex1` lacks additive chain-group structure and `openLoopComplex.C2 = Empty`, even `0 : Int` satisfies `NonZeroHomology1 openLoopComplex 0` (`zero_is_nonzero_homology_on_open_loop`); do not import `NonZeroHomology1` into `ANA-000` as an ordinary nonzero-homology claim.
- **`Provenance & Boundary Link`:** Reconstructs `E-07`, `WDP-P001-007..013`, and Table E of [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md).

### 2.3 Endpoint-Marking 5-Field `(D, F, I, U, Q)` Regime & Cost-1 Insufficiency on `R2L` (`GCA-C2-03`)

- **`Claim ID` & `Status`:** `GCA-C2-03` — `DERIVED_CONSTRUCTIVE` (exact item minimum under bounded comparison class; does not count generation of the two starting endpoints).
- **`Holds On (Terms)`:**
  - **Task:** Separate the already-present pair `(0, 1)` on `R2L = ⟨data := 2, forms := [], insts := [], rules := [], reqs := [(0, 1)]⟩`.
  - **Comparison Class:** Sequences `δ : List Item` over `{newDatum, newForm a (a ≥ 1), newInst f args, newRuleAll f}` valid under `validResponse R2L 0 1 δ`.
  - **Cost Measure:** Item count `mu1 δ = δ.length`.
- **`Lean / Code Receipt`:** [Ch02_FibersAndU1.lean](lean4/GenesisAtlas/Ch02_FibersAndU1.lean) — `no_insts_no_separation` (`[propext]`), `applyDelta_single` (`[propext]`), `applyDelta_pair` (`[propext, Quot.sound]`), `cost1_insufficient_R2L` (`[propext]`), `validResponse_R2L` (`[propext]`), `reversed_order_fails` (`[propext]`); Python check over the bounded item menu in [test_chunk1_rungs01.py](code/tests/test_chunk1_rungs01.py) (`test_u1_r2l_minimality_and_mutation_controls`).
- **`Obstructed Inference / Countermodel`:** Zero 1-item deltas yield a separable state on `R2L` (`cost1_insufficient_R2L`), because `newInst` cannot precede `newForm` (`reversed_order_fails`), and states with `insts = []` cannot separate `(0, 1)` (`no_insts_no_separation`). The dependency census for `applyDelta_pair` lists `propext` and `Quot.sound`.
- **`Provenance & Boundary Link`:** Reconstructs `E-03` / `WDP-P000-007` and `003_u1_genesis/lean4/Derivation/Minimality.lean`.

### 2.4 Cost-2 Unary Item Minimum `(2, 1)`, `markedAlpha`/`markedOmega` Swap Iso, Binary Responses `(2, 2)` & Erasure (`GCA-C2-04`)

- **`Claim ID` & `Status`:** `GCA-C2-04` — `DERIVED_CONSTRUCTIVE` (item minimum only; `S(2) -> S(3)` glyph-spelling bridge kept `OPEN`).
- **`Holds On (Terms)`:**
  - **Task:** Separate `(0, 1)` on `R2L` (which already contains two data and a separation requirement) with minimal secondary arity cost among length-2 responses.
  - **Comparison Class:** Valid 2-item sequences `δ = [a, b]` under `validResponse R2L 0 1 δ`.
  - **Cost Measure:** Lexicographic `(mu1 δ, aritySum δ)` — two construction items (`newForm`, `newInst`) and unary arity; does not count generation of the original endpoints.
- **`Lean / Code Receipt`:** [Ch02_FibersAndU1.lean](lean4/GenesisAtlas/Ch02_FibersAndU1.lean) — `deltaMarkedAlpha_valid`, `deltaMarkedOmega_valid`, `deltaBL_valid`, `deltaBD_valid`, `mu2_unary_unique_R2L`, `markedAlpha_markedOmega_datum_swap_iso` (all `[propext, Quot.sound]`), `uniform_rule_erases_separation` (`[propext]`); Python check `test_u1_r2l_minimality_and_mutation_controls` in [test_chunk1_rungs01.py](code/tests/test_chunk1_rungs01.py).
- **`Obstructed Inference / Countermodel`:**
  1. Requiring `aritySum [a, b] ≤ 1` isolates the two endpoint-marking responses `deltaMarkedAlpha` and `deltaMarkedOmega` (`(2, 1)`, formerly named `deltaU0`/`deltaU1`) uniquely via constructive pattern elimination (`mu2_unary_unique_R2L`). Their resulting regimes `markedAlpha` and `markedOmega` (formerly `U0`/`U1`) are two marked alternatives related by datum swap (`markedAlpha_markedOmega_datum_swap_iso`), NOT the foundational passage from `U₀` to `U₁`. `RegimeIso` checks inverse data equations and instance membership in both directions; the swap reverses the ordered requirement `(0,1)`. Relaxing arity sum to `2` admits binary responses `deltaBL` and `deltaBD` at `(2, 2)`.
  2. Appending `newRuleAll 0` after `deltaMarkedAlpha` collapses separation while keeping data/insts intact (`uniform_rule_erases_separation`, `TFQ-0385` / `WDP-P000-017`).
  3. As logged in Tables A, C, and E of [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md), this `(2, 1)` item minimum does **not** settle `k ≥ 1` fresh glyph types without a separate spelling/reader term (`S(2) -> S(3)` remains `OPEN`).
- **`Provenance & Boundary Link`:** Reconstructs `WDP-P000-008`, `mu2_unique`, `isoU1U0`, `TFQ-0385` (`UniformRuleErasesSeparation`), and Table E (`markedAlpha`/`markedOmega` rename).

### 2.5 Asymmetric `(2, 1)` vs. Distinct Symmetric Endpoint-Exchange Task `(3, 2)` (`GCA-C2-05`)

- **`Claim ID` & `Status`:** `GCA-C2-05` — `DERIVED_CONSTRUCTIVE` (upper witness `(3, 2)` on separate task; no lower-bound identification with `(2, 1)`).
- **`Holds On (Terms)`:**
  - **Task:** Populate one binary form instantiated in **both** orientations `(0, 1)` and `(1, 0)` on `R2L`.
  - **Comparison Class:** Valid item sequences under `validResponse R2L 0 1 δ`.
  - **Cost Measure:** Pair `(item count, aritySum) = (3, 2)`.
- **`Lean / Code Receipt`:** [Ch02_FibersAndU1.lean](lean4/GenesisAtlas/Ch02_FibersAndU1.lean) — `exchange_delta_cost_3_2` (`[propext]`) computes the cost and resulting instance list. Python checks `valid_response` for that list of edits in [test_chunk1_rungs01.py](code/tests/test_chunk1_rungs01.py).
- **`Obstructed Inference / Countermodel`:** Conflating the asymmetric `(2, 1)` one-pair minimum (`mu2_unary_unique_R2L`) with symmetric endpoint exchange `(3, 2)` fails because they solve different tasks under different instance requirements. No Lean minimality theorem for the `(3, 2)` task is asserted here.
- **`Provenance & Boundary Link`:** Reconstructs Grok Pass `grok_passes_0-4_results.md` §2 Pass 3 row `Endpoint exchange (3,2)`.

### 2.6 `BypassContact`: Occasion-Bound `Answered` Warrant vs. Orbit Coverage (`GCA-C2-06`)

- **`Claim ID` & `Status`:** `GCA-C2-06` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** `ContactHistory` records `covered`, `bypassLoaded`, `bypassReported`, `namedPeer`, `currentSample`, `releasedByChoice`, and `selectedPresent`. `Answered` requires coverage, reporting any loaded bypass, and all four occasion-specific fields. Who supplies routing and peer identity externally stays `OPEN`.
- **`Lean / Code Receipt`:** [Ch02_FibersAndU1.lean](lean4/GenesisAtlas/Ch02_FibersAndU1.lean) — `liveWired_answered`, `warrants_answered_iff`, `list_warrants_answered_iff_dec`, `defeat_tapped_motor`, `defeat_public_cue`, `defeat_earlier_replay`, `defeat_disjoint_pair`, `orbit_coverage_does_not_entail_answered` (all `[]`, zero `propext`); Python single-bit sensitivity test `test_bypass_contact_defeats_and_single_bit_sensitivity` in [test_chunk1_rungs01.py](code/tests/test_chunk1_rungs01.py).
- **`Obstructed Inference / Countermodel`:** Every single defeat mode (`tapped`, `cueStroke`, `replay`, `disjoint`) retains `covered = true` while failing `Answered` (`orbit_coverage_does_not_entail_answered`). Orbit coverage alone does not license occasion-bound `Answered`.
- **`Provenance & Boundary Link`:** Reconstructs `experiments/0_u0_u1_genesis_results/reading_path/02_whose_answer_reached_me.md` (`BypassContact` / `003` Pass 3 row `Reciprocal credit`).

---

## Chapter 3 — `S(n)` Witness Tower, `MSS-N` Grammar & Conditional Capacity

Chapter 3 enforces a three-way boundary between Sense (a) wire section–retraction maps, Sense (b) symmetric actions and alphabet-size separation, and `S(n)` witness-tower glyph accounting, pins mandatory `Table B` refutations (`TFQ-0520`, `MSS-2 ≠ S(2)`, inert `snImport`), and formalizes `LawfulLift`, external `Resolves`, three-way `EvolutionStep`, constructive `fin_pigeonhole`, conditional capacity `HasCapacity`, and exponential `pow2` backlog growth — together with explicit boundary witnesses showing that `glyphCount` is currently declared accounting and `WitnessTower` does not yet force progress. All `51` public theorems compile in [lean4/GenesisAtlas/Ch03_SnMssnCapacity.lean](lean4/GenesisAtlas/Ch03_SnMssnCapacity.lean) (`0 sorry`, `0 Classical.choice`, `0` custom `axiom` declarations), paired with Python finite controls in [code/controls/chunk2_sn_endogenous_controls.py](code/controls/chunk2_sn_endogenous_controls.py).

### 3.1 Sense (a) Section–Retraction, Demand Accounting & Pre-Repair Defects (`GCA-C3-01`)

- **`Claim ID` & `Status`:** `GCA-C3-01` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Parties supply subset lists `W, D, B : List Nat` with `Nodup` invariants for `demand_accounting`, section–retraction maps `u, r` preserving the old image `r (u a) = Sum.inl a`, and explicit pre-repair `SnPresentation` vs. tagged repair maps.
- **`Lean / Code Receipt`:** [Ch03_SnMssnCapacity.lean](lean4/GenesisAtlas/Ch03_SnMssnCapacity.lean) — `removeAll_nil` (`[]`), `removeAll_cons` (`[]`), `nodup_subset_length` (`[propext]`), `removeAll_nodup` (`[propext]`), `removeAll_length` (`[propext]`), `demand_accounting` (`[propext, Quot.sound]`), `supplied_tag_separates` (`[]`), `old_image_injective` (`[]`), `off_image_not_implied` (`[propext, Quot.sound]`), `observation_not_implied` (`[propext]`), `repair_not_implied` (`[]`), `refusal_token_round_trip_changes_input` (`[propext]`), `refusal_token_not_recovered` (`[propext]`), `carrier_card_table_disagrees_with_higher` (`[]`), `answer_transport_free_bits` (`[propext]`); Python check `test_sense_three_way_separation_and_table_b_refutations` in [test_chunk2_sn_endogenous.py](code/tests/test_chunk2_sn_endogenous.py).
- **`Obstructed Inference / Countermodel`:** Inverting `u` on its old image leaves off-image elements, new-stage observations, and obstructions unconstrained (`off_image_not_implied`, `observation_not_implied`, `repair_not_implied`); `unconstrainedSectionLift` drops `.nonDescent` to `.ground` (`refusal_token_not_recovered`); `UnrepairedCarrier.higher 0 0` inhabits stage `0` against `carrierCard 0 = 0`; and extending from `|A| = 1` to `|B| = 3` over `Bool` leaves `|Q|^{|B|-|A|} = 4` free extensions (`answer_transport_free_bits`).
- **`Provenance & Boundary Link`:** Reconstructs `E-06`, `WDP-P001-005..010`, `014`, `019` (`SnCarrierDischarge.lean`), and `002_sn_mssn/lean4/Paper001.lean`.

### 3.2 Sense (b) Symmetric Actions & Choice-Free Alphabet Separation (`GCA-C3-02`)

- **`Claim ID` & `Status`:** `GCA-C3-02` — `DERIVED_CONSTRUCTIVE` (replaces historical `Classical.choice` in `unequal_finite_alphabets_not_iso`).
- **`Holds On (Terms)`:** Finite alphabets `Fin n`, word monoid isomorphisms `MonoidIso`, and `Indecomposable` singletons `[a]`.
- **`Lean / Code Receipt`:** [Ch03_SnMssnCapacity.lean](lean4/GenesisAtlas/Ch03_SnMssnCapacity.lean) — `indecomposable_singleton` (`[propext, Quot.sound]`), `not_indecomposable_long` (`[propext]`), `indecomposable_iff` (`[propext, Quot.sound]`), `iso_preserves_indecomp` (`[]`), `iso_letters` (`[propext, Quot.sound]`), `fin_pigeonhole` (`[propext, Quot.sound]`), `unequal_fin_monoids_not_iso` (`[propext, Quot.sound]`), `swapFin2_involutive` (`[propext, Quot.sound]`), `fin26_not_inj_into_fin2` (`[propext, Quot.sound]`).
- **`Obstructed Inference / Countermodel`:** No `MonoidIso` exists between `Fin (n + 1)` and `Fin n`, established here constructively via `fin_pigeonhole` and `headFinLetter` with zero `Classical.choice` (`Table D` remediation); discrete `Fin 2` vs. `Fin 26` admits no injective map (`fin26_not_inj_into_fin2`), distinct from the `C_2` involutive swap `swapFin2` on `Fin 2`.
- **`Provenance & Boundary Link`:** Reconstructs `E-07`, `WDP-P001-012..013`, `Paper001.lean`, and Table D of [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md).

### 3.3 Mandatory Refutations & Inert-Import Firewalls (`GCA-C3-03`)

- **`Claim ID` & `Status`:** `GCA-C3-03` — `REFUTED` / `STRUCTURAL_OBSTRUCTION` (`S(2)->S(3)` glyph bridge and `004_genesis_ongoing` 15 partial seeds stay `OPEN`).
- **`Holds On (Terms)`:** Stage table `carrierCard` `(0, 1, 2, 2, 4, 5, 6)`, formula `baseCard g = 1 + g + 3*g^2`, connected components `snPi0`, and `.openStatus` import boxes at licensed lift depth `0`.
- **`Lean / Code Receipt`:** [Ch03_SnMssnCapacity.lean](lean4/GenesisAtlas/Ch03_SnMssnCapacity.lean) — `postnikov_preserves_pi0_refutes_sn_tower` (`[]`), `table_ne_base_stage_zero` (`[propext, Quot.sound]`), `mss2_ne_s2_base` (`[propext, Quot.sound]`), `no_alphabet_matches_stages_one_two` (`[propext, Quot.sound]`), `sn_import_does_not_derive_apart` (`[]`); Python bounded sweep `test_sense_three_way_separation_and_table_b_refutations` (`0` matches for stage `0` and stage `2` across `g ∈ [0, 200)`).
- **`Obstructed Inference / Countermodel`:** `snPi0 0 = 0 ≠ 1 = snPi0 1` refutes single-space Postnikov identification (`TFQ-0520`); `MSS-2 ≠ S(2)` and no alphabet size `g` matches stage `0` or stage `2` of `baseCard` (`table_ne_base_stage_zero`, `mss2_ne_s2_base`, `no_alphabet_matches_stages_one_two`); and an `.openStatus` import box holds on a 1-point model with empty apartness (`sn_import_does_not_derive_apart`).
- **`Provenance & Boundary Link`:** Reconstructs `TFQ-0520`, `TFQ-0510`, `TFQ-0528`, `SnCarrierPfp.lean`, and `FINDINGS_AND_ROADMAP.md` (`004_genesis_ongoing` seeds `1–10`, `16`, `22–25` remain `OPEN`).

### 3.4 `Stage`, `LawfulLift`, Anti-Cheat `zeroCost_surj`, `Resolves` & Declared-Accounting / Tower Boundaries (`GCA-C3-04`)

- **`Claim ID` & `Status`:** `GCA-C3-04` — `DERIVED_CONSTRUCTIVE` (with `glyphCount` spelling/reader and `WitnessTower`-to-`EvolutionStep` connection `OPEN`).
- **`Holds On (Terms)`:** Supplied `Stage X` (`glyphCount : Nat`, arbitrary `Expr`, `rep : X → Expr`), `LawfulLift S S'` carrying `retract_iff`, `zeroCost_surj`, and `forget_rep`, external separation predicate `Resolves need S'`, and `WitnessTower X` carrying `stage` and `liftAt` only.
- **`Lean / Code Receipt`:** [Ch03_SnMssnCapacity.lean](lean4/GenesisAtlas/Ch03_SnMssnCapacity.lean) — `not_eliminable_of_obstruction`, `LawfulLift.sectionLaw`, `LawfulLift.embed_inj`, `LawfulLift.retract_off_image_none`, `LawfulLift.preservesPrior`, `no_zeroCost_lift_unit_to_bool`, `oracle_sum_cheat_blocked_by_zeroCost_surj`, `rule1_elimination_nonvacuous`, `repCompat_blocks_obstruction_resolution`, `resolves_blocks_constant_report_on_bool`, `zero_glyph_stage_resolves_bool_identity`, `blind_tower_never_resolves` (all `[]`).
- **`Obstructed Inference / Countermodel`:**
  1. `zeroCost_surj` blocks smuggled `Unit → Bool` or `E → E ⊕ (E × Y)` capacity at zero glyph cost while leaving unused-capacity elimination inhabited (`rule1_elimination_nonvacuous`); forcing `S'.rep x = l.embed (S.rep x)` blocks resolving existing obstructions (`repCompat_blocks_obstruction_resolution`).
  2. `glyphCount` is currently declared accounting with no spelling or reader relating it to `Expr`: `zeroGlyphStage` (`glyphCount := 0, Expr := Bool, rep := id`) resolves Boolean identity (`zero_glyph_stage_resolves_bool_identity`). Before claiming a genuine glyph minimum, `MSS-N` must specify what counts as a glyph, how expressions are formed and read, and which new information an admissible change can obtain (`OPEN`).
  3. `WitnessTower` supplies stages and lawful lifts without attaching demand, admissibility, resolution, minimality, or productivity conditions: `blindTower` inhabits `WitnessTower` yet fails `Resolves id` at every stage (`blind_tower_never_resolves`). Connecting `EvolutionStep` certificates to `WitnessTower` stays `OPEN`.
- **`Provenance & Boundary Link`:** Reconstructs `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/gemini/jeremys_insanity.lean` §3 (`Prompts 5 & 9`) and Table E of [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md).

### 3.5 Three-Way `EvolutionStep` & Unique Minimal Lift Cost (`GCA-C3-05`)

- **`Claim ID` & `Status`:** `GCA-C3-05` — `DERIVED_CONSTRUCTIVE` (folding / erasure / cancellation contract stays `OPEN`).
- **`Holds On (Terms)`:**
  - **Task:** Resolve demand `need : X -> Y` from base stage `S`.
  - **Comparison Class:** All lifts `l : LawfulLift S S'` satisfying `C.Admissible S' l` and `Resolves need S'`.
  - **Cost Measure:** Declared `l.addedGlyphs : Nat` (additive count law `g' = g + addedGlyphs`).
- **`Lean / Code Receipt`:** [Ch03_SnMssnCapacity.lean](lean4/GenesisAtlas/Ch03_SnMssnCapacity.lean) — `eliminate_not_minimalLift` (`[propext, Quot.sound]`), `stuck_not_resolvable` (`[]`), `minimalLift_rules_out_zero_cost` (`[propext, Quot.sound]`), `minimalLift_cost_unique` (`[propext, Quot.sound]`).
- **`Obstructed Inference / Countermodel`:** The three `EvolutionStep` branches (`eliminate`, `minimalLift`, `stuck`) are mutually incompatible for one `(S, need, C)`, and any two admissible resolving `minimalLift` witnesses under `C` agree on their minimal `addedGlyphs` (`minimalLift_cost_unique`). **Erasure/folding fence:** `eliminate` means zero added glyphs (`addedGlyphs = 0` under `g' = g + addedGlyphs`) and `LawfulLift.preservesPrior` preserves prior report separations; it cannot reduce the glyph inventory or merge previously distinct reports. Folding, cancellation, or collapse needs its own explicit contract (`OPEN`).
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §3 (`Jeremy's Two Laws` + explicit `stuck` boundary) and Table E of [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md).

### 3.6 Conditional Capacity Lower Bound, Cantor Diagonal & `pow2` Backlog Growth (`GCA-C3-06`)

- **`Claim ID` & `Status`:** `GCA-C3-06` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:**
  - **Task:** Injectively distinguish `m` elements of `Fin m` (`∀ x y, S'.rep x = S'.rep y → x = y`).
  - **Comparison Class:** Stages `S'` satisfying `HasCapacity cap S'` (injective code into `Fin (cap S'.glyphCount)`).
  - **Cost Measure:** Declared expressive capacity `cap S'.glyphCount`.
- **`Lean / Code Receipt`:** [Ch03_SnMssnCapacity.lean](lean4/GenesisAtlas/Ch03_SnMssnCapacity.lean) — `bounded_capacity_forces_obstruction`, `capacity_lower_bound_of_resolves`, `pow2_ge_succ`, `backlog_never_zero`, `frugal_delta` (all `[propext, Quot.sound]`), `cantor_no_surjection` (`[propext]`); Python check `test_capacity_pigeonhole_and_frugal_backlog` in [test_chunk2_sn_endogenous.py](code/tests/test_chunk2_sn_endogenous.py).
- **`Obstructed Inference / Countermodel`:** Any report map `Fin (n + 1) -> Fin n` forces a static obstruction (`bounded_capacity_forces_obstruction`); no stage of capacity `< m` separates `Fin m` (`capacity_lower_bound_of_resolves`); no `P` parameterizes all predicates `P -> Bool` (`cantor_no_surjection`); and `pow2 s - s ≥ 1` grows by `pow2 n - 1` per frugal stage step (`backlog_never_zero`, `frugal_delta`).
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §3b (`Prompts 4 & 7`) and `glm/jeremys_insanity.lean` §§0–3.

---

## Chapter 4 — Dynamic Horizon, One-Copy Complementarity & Endogenous Self-Improvement

Chapter 4 separates one-step lookahead failure from open-loop and adaptive finite-horizon equivalence (`SameReportTree ↔ obsTrajectory`), establishes one-copy complementary bit-erasing and policy-dependent XOR no-go bounds (`compSys`, `disturbSys`), and contrasts internal instrument calibration (`endogenous_self_improvement_unlocks_A`) against structural blind spots and parity-pooled mirror symmetries (`structural_limit_B_survives_all_self_improvement`, `mirror_pooling_cannot_recover_handedness`). All `17` public theorems compile in [lean4/GenesisAtlas/Ch04_HorizonAndEndogenous.lean](lean4/GenesisAtlas/Ch04_HorizonAndEndogenous.lean) (`0 sorry`, `0 Classical.choice`, `0` custom `axiom` declarations), paired with exhaustive depth checks in [code/controls/chunk2_sn_endogenous_controls.py](code/controls/chunk2_sn_endogenous_controls.py).

### 4.1 Dynamic Static-Predictor Refusal & Trajectory Equivalence (`GCA-C4-01`)

- **`Claim ID` & `Status`:** `GCA-C4-01` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Deterministic transition system `DynamicSystem X A P` with step map `step : X -> A -> X` and report map `rep : X -> P`.
- **`Lean / Code Receipt`:** [Ch04_HorizonAndEndogenous.lean](lean4/GenesisAtlas/Ch04_HorizonAndEndogenous.lean) — `no_static_next_predictor` (`[]`), `no_static_next_need_decoder` (`[Quot.sound]`), `sameReportTree_blinds_strategy` (`[propext]`), `sameReportTree_iff_obsTrajectory` (`[propext]`).
- **`Obstructed Inference / Countermodel`:** Matching depth-`(t + 1)` report trees force identical outputs across every depth-`t` adaptive strategy (`sameReportTree_blinds_strategy`) and coincide iff open-loop observation trajectories agree on all action words of length `≤ t` (`sameReportTree_iff_obsTrajectory`).
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §2 & §7 (`Self-Prompt 2`).

### 4.2 Strict Depth-`(T + 1)` Horizon Separation (`GCA-C4-02`)

- **`Claim ID` & `Status`:** `GCA-C4-02` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:**
  - **Task:** Distinguish hidden Boolean coordinate `(false, 0)` from `(true, 0)` on `horizonSys T` (which reveals `s.1` only at `T + 1 ≤ s.2`).
  - **Comparison Class:** All adaptive strategies `AdaptiveStrategy Unit Bool Bool d`.
  - **Cost Measure:** Adaptive query depth `d`.
- **`Lean / Code Receipt`:** [Ch04_HorizonAndEndogenous.lean](lean4/GenesisAtlas/Ch04_HorizonAndEndogenous.lean) — `strict_horizon_separation` (`[propext, Quot.sound]`); Python sweep `test_horizon_separation_and_one_copy_disturbance_sensitivity` across `T = 0..4`.
- **`Obstructed Inference / Countermodel`:** Every strategy of depth `≤ T` fails via `SameReportTree (horizonSys T) (T + 1) (false, 0) (true, 0)`, whereas `runUnitsAndRead (T + 1)` resolves the pair at depth `T + 1`.
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §7 (`strict_horizon_separation`).

### 4.3 One-Copy Complementary Bit-Erasing (`compSys`) (`GCA-C4-03`)

- **`Claim ID` & `Status`:** `GCA-C4-03` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Single prepared copy `(z, x, none)` under `compSys`, where `.mZ` reveals `z` and resets `x := false`, while `.mX` reveals `x` and resets `z := false`.
- **`Lean / Code Receipt`:** [Ch04_HorizonAndEndogenous.lean](lean4/GenesisAtlas/Ch04_HorizonAndEndogenous.lean) — `no_adaptive_strategy_recovers_both_complementary_bits` (`[propext]`), `compSys_resolves_single_bit_at_horizon_one` (`[propext]`).
- **`Obstructed Inference / Countermodel`:** No finite adaptive strategy of any depth `t` recovers `(z, x)` jointly from one copy, even though depth `1` resolves either single bit (`compSys_resolves_single_bit_at_horizon_one`).
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §7 (`compSys`).

### 4.4 Policy-Dependent One-Copy XOR Disturbance vs. Pairwise Separation (`GCA-C4-04`)

- **`Claim ID` & `Status`:** `GCA-C4-04` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** One-copy `ReplySystem` `disturbSys` on `BitPair = Bool × Bool` reading `bitAt x a` while erasing the complementary bit `!a`.
- **`Lean / Code Receipt`:** [Ch04_HorizonAndEndogenous.lean](lean4/GenesisAtlas/Ch04_HorizonAndEndogenous.lean) — `disturb_erases` (`[]`), `disturb_pairwise_detectable` (`[]`), `disturb_strategy_collision` (`[propext]`), `disturb_no_xor_recovery` (`[propext]`); Python check `test_horizon_separation_and_one_copy_disturbance_sensitivity` (`0/128` depth-2 solvers under erasure vs. `>0` when erasure is disabled).
- **`Obstructed Inference / Countermodel`:** Every distinct pair of `BitPair` states is separated by some 1-action experiment (`disturb_pairwise_detectable`), yet every fixed `ReplyTree Bool Bool Bool d` meets a policy-dependent colliding pair (`zeroPair`, `lostInput s`) with opposite XOR (`disturb_strategy_collision`, `disturb_no_xor_recovery`).
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §11 (`Codex Round 2`).

### 4.5 Endogenous Self-Improvement vs. Invariant Structural Limits (`GCA-C4-05`)

- **`Claim ID` & `Status`:** `GCA-C4-05` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Ambient `ReplySystem` `ambientSys` with legal actions `probe`, `buildInstrument`, `inspectA` over `AmbientState = Bool × Bool × Bool`.
- **`Lean / Code Receipt`:** [Ch04_HorizonAndEndogenous.lean](lean4/GenesisAtlas/Ch04_HorizonAndEndogenous.lean) — `present_arrangement_blind_to_A` (`[propext]`), `endogenous_self_improvement_unlocks_A` (`[]`), `structural_limit_B_survives_all_self_improvement` (`[propext]`); Python check `test_endogenous_self_improvement_and_mirror_transversality`.
- **`Obstructed Inference / Countermodel`:** Policies satisfying `NoBuildAction` cannot distinguish `targetA` from uncalibrated state `false` (`present_arrangement_blind_to_A`), whereas legal execution `calibrateAndInspectA` unlocks `s.1` (`endogenous_self_improvement_unlocks_A`); by contrast, `targetB` (`s.2.1`) remains collapsed under every finite `ReplyTree` over `ambientSys` actions until an external `inspectB` channel is supplied.
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §14 (`ASI Synthesis`).

### 4.6 Mirror Parity Pooling vs. Transverse Channel (`GCA-C4-06`)

- **`Claim ID` & `Status`:** `GCA-C4-06` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** `MirrorState = Bool × Bool` with handedness involution `mirrorInv s = (s.1, !s.2)`, invariant channel `echoRep`, and transverse channel `asymRep`.
- **`Lean / Code Receipt`:** [Ch04_HorizonAndEndogenous.lean](lean4/GenesisAtlas/Ch04_HorizonAndEndogenous.lean) — `echoRep_inv` (`[]`), `mirror_pooling_cannot_recover_handedness` (`[]`), `mirror_transverse_channel_resolves` (`[]`); Python check `test_endogenous_self_improvement_and_mirror_transversality`.
- **`Obstructed Inference / Countermodel`:** Pooling `k` copies of any `mirrorInv`-invariant `echoRep` collapses handedness `s.2` for every decoder (`mirror_pooling_cannot_recover_handedness`), whereas pairing `(echoRep s, asymRep s)` resolves `s` cleanly.
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §14 (`FUGU Mirror witness`).

---

## Chapter 5 — Finite Obstruction Calculus, Multi-Observer Gluing & Cyclic Monodromy

Chapter 5 formalizes the gap between local consistency and global section gluing: local edge validity vs. global triangle coloring failure, mutual coherence of partial translations, linear-code parity shrinkage vs. sender-view conflict chromaticity (`K = 2` needing `3` tags), multi-observer family adequacy vs. cyclic `+1 mod 3` monodromy, constructive quotient `faithful_iff_noDrift` with cover-refinement invariance (`cover_refinement_preserves_drift`), and discrete `ℤ/2` / `ℤ` cycle cochain obstructions (`(2, 2, 2)`). All `36` public theorems compile in [lean4/GenesisAtlas/Ch05_ObstructionAndGluing.lean](lean4/GenesisAtlas/Ch05_ObstructionAndGluing.lean) (`0 sorry`, `0 Classical.choice`, `0` custom `axiom` declarations), paired with finite controls in [code/controls/chunk3_foc_bell_controls.py](code/controls/chunk3_foc_bell_controls.py).

### 5.1 Local Edge Validity, Partial Translations & Mutual Coherence (`GCA-C5-01`)

- **`Claim ID` & `Status`:** `GCA-C5-01` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Local 2-coloring predicate `localEdgeValid` on `Fin 3`, and partial maps `PartialTranslation P₁ P₂` with mutual inverse coherence `Coherent t` and symmetric identification `TransIdent t`.
- **`Lean / Code Receipt`:** [Ch05_ObstructionAndGluing.lean](lean4/GenesisAtlas/Ch05_ObstructionAndGluing.lean) — `triangle_local_edges_valid_but_no_global_2coloring` (`[propext]`), `coherent_r12_inj`, `coherent_r21_inj`, `one_way_round_trip_not_coherent`, `sharedCore_fst_inj`, `sharedCore_snd_inj`, `r12_inj_with_r21_collapse_not_coherent`, `common_carrier_requires_partial_matching`, `coherent_implies_partial_matching`, `asymmetric_collapse_fails_partial_matching` (`[]`), `partial_coherent_non_total_example` (`[propext]`).
- **`Obstructed Inference / Countermodel`:** Local edge validity does not extend to a global 2-coloring on `C₃`; one-sided round trips break injectivity of `SharedCore` and `PartialMatching` (`one_way_round_trip_not_coherent`, `asymmetric_collapse_fails_partial_matching`), whereas mutual `Coherent` forces `PartialMatching (TransIdent t)`.
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §4 (`Prompt 8`).

### 5.2 Linear-Code Fiber Shrinkage & Sender-View Chromaticity (`GCA-C5-02`)

- **`Claim ID` & `Status`:** `GCA-C5-02` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Even-parity subspace of `Bool³`, 3-vertex path differences `pathDiff`, and finite maps `(q : X → P, h : X → H, f : X → Y)` with conflict graph `ViewConflict q h f`.
- **`Lean / Code Receipt`:** [Ch05_ObstructionAndGluing.lean](lean4/GenesisAtlas/Ch05_ObstructionAndGluing.lean) — `even_parity_code_injective_on_first_two` (`[propext]`), `path_cochain_determined_by_diff_and_offset` (`[propext, Quot.sound]`), `validViewTag_iff_proper_coloring` (`[]`), `view_conflict_self_loop_blocks_all_tags` (`[]`), `sender_view_k2_needs_three_tags` (`[propext]`); Python check `test_monodromy_chromaticity_and_cochain_exactness` in [test_chunk3_foc_bell.py](code/tests/test_chunk3_foc_bell.py) (`0/8` 2-tag maps pass).
- **`Obstructed Inference / Countermodel`:** Even though every `senderQ`-fiber has size bound `K ≤ 2`, the induced `ViewConflict` triangle `{u, v, w}` blocks every 2-tag view encoder while `3` tags resolve `senderF` (`sender_view_k2_needs_three_tags`); a self-loop in `ViewConflict` blocks all finite tag budgets (`view_conflict_self_loop_blocks_all_tags`).
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §§5–5b (`Prompt 10`).

### 5.3 Multi-Observer Family Adequacy vs. Cyclic `+1 mod 3` Monodromy (`GCA-C5-03`)

- **`Claim ID` & `Status`:** `GCA-C5-03` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Indexed `ObserverFamily X n P` (`JointRep`, `JointAdequate`) vs. three pairwise `Coherent` partial translations `(t12, t23, t31)` on `Fin 3` with `+1 mod 3` twist on `t31` and inhabited witness `c : C` where stated.
- **`Lean / Code Receipt`:** [Ch05_ObstructionAndGluing.lean](lean4/GenesisAtlas/Ch05_ObstructionAndGluing.lean) — `joint_adequate_while_each_observer_obstructed`, `pairwise_coherent_triple_monodromy_fails`, `triple_monodromy_no_inhabited_carrier` (`[propext, Quot.sound]`), `triple_monodromy_forces_collapse` (`[propext]`), `empty_carrier_vacuously_commutes` (`[]`).
- **`Obstructed Inference / Countermodel`:** Each single observer can fail (`StaticObs`) while `JointRep` succeeds; conversely, pairwise coherent translations can fail `TripleCoherent` and force any inhabited carrier `C` to collapse (`triple_monodromy_no_inhabited_carrier`), whereas `Empty` vacuously satisfies the equations (`empty_carrier_vacuously_commutes`).
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §6 (`Self-Prompt 1`).

### 5.4 `BundleTerms` Quotient `faithful_iff_noDrift` & Cover-Refinement Invariance (`GCA-C5-04`)

- **`Claim ID` & `Status`:** `GCA-C5-04` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Observer bundle `BundleTerms X n`, equivalence closure `TokenPath`, `NoDrift T`, structure-preserving embeddings `SubBundle T T'`, `twistedBundle`, and `flatBundle`.
- **`Lean / Code Receipt`:** [Ch05_ObstructionAndGluing.lean](lean4/GenesisAtlas/Ch05_ObstructionAndGluing.lean) — `tokenPath_names`, `subBundle_lifts_path`, `flatBundle_has_faithful_carrier` (`[]`), `tracking_closes` (`[propext]`), `faithful_iff_noDrift`, `cover_refinement_preserves_drift`, `twisted_no_faithful_carrier`, `twisted_refinement_no_faithful_carrier` (`[propext, Quot.sound]`); Python check `test_monodromy_chromaticity_and_cochain_exactness` (`0` twisted global sections vs. `2` flat).
- **`Obstructed Inference / Countermodel`:** A faithful common carrier exists iff all closed token paths satisfy `NoDrift` (`faithful_iff_noDrift`); refining a drifted bundle (`twistedBundle`) with additional observers respecting `SubBundle` cannot restore a faithful carrier (`twisted_refinement_no_faithful_carrier`).
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §10 (`Codex Round 2`).

### 5.5 Discrete `H¹(C₃; ℤ/2)` & Path Cochain Exactness (`GCA-C5-05`)

- **`Claim ID` & `Status`:** `GCA-C5-05` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** `Bool`-valued (`ℤ/2ℤ`) 0-cochains `Fin 3 → Bool` and coboundary operator `cycle3Delta`.
- **`Lean / Code Receipt`:** [Ch05_ObstructionAndGluing.lean](lean4/GenesisAtlas/Ch05_ObstructionAndGluing.lean) — `cycle3_coboundary_even`, `cycle3_all_true_not_coboundary`, `path_every_1cochain_is_coboundary`, `cycle3_coboundary_iff_even`, `cycle3_single_defect_not_coboundary` (all `[propext]`); Python check `z2_coboundary_count = 4`.
- **`Obstructed Inference / Countermodel`:** Every 1-cochain on the open 3-path integrates (`path_every_1cochain_is_coboundary`), whereas on `C₃` a triple `(d₀, d₁, d₂)` is a coboundary iff its XOR sum vanishes (`cycle3_coboundary_iff_even`), blocking `(true, true, true)` and `(true, false, false)`.
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §8 (`C₃` cohomology).

### 5.6 Integer Cycle `(2, 2, 2)` Non-Exactness & CH11 Boundary (`GCA-C5-06`)

- **`Claim ID` & `Status`:** `GCA-C5-06` — `DERIVED_CONSTRUCTIVE` (Lean non-exactness) + `FINITE_CONTROL` (rational open-path & `ℓ¹` checks; written `(0, 6, 4)` table stays non-Lean per `Table A`).
- **`Holds On (Terms)`:** Integer 0-cochains `g : Fin 3 → Int`, coboundaries `(g 0 - g 1, g 1 - g 2, g 2 - g 0)`, and rational 3-edge weights `w = (2, 2, 2)`.
- **`Lean / Code Receipt`:** [Ch05_ObstructionAndGluing.lean](lean4/GenesisAtlas/Ch05_ObstructionAndGluing.lean) — `int_cycle3_coboundary_sum_zero` (`[propext, Quot.sound]`), `int_cycle3_222_not_coboundary` (`[propext, Quot.sound]`); Python `Fraction` control `test_monodromy_chromaticity_and_cochain_exactness` (`path_tree_residual = 0`, `min_l1_222_over_Z = 6`).
- **`Obstructed Inference / Countermodel`:** Every integer 3-cycle coboundary sums to zero (`int_cycle3_coboundary_sum_zero`), blocking `(2, 2, 2)` (`int_cycle3_222_not_coboundary`) and keeping `ℓ¹ = 6` nonzero even when an open spanning path attains `0`. The archived CH11 `(0, 6, 4)` cost minimum is not credited to `tfq_0588` Lean.
- **`Provenance & Boundary Link`:** Reconstructs `grok_passes_5_plus_results.md` §1 (`Chapter 11 descent` / `WDP-CH11-P02`) & Table A of [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md).

---

## Chapter 6 — Signed Bell Reconstructions & Negative-Mass Bounds

Chapter 6 establishes the nonnegative integer CHSH ceiling `|S| ≤ 2·W`, records PR-box local consistency alongside global non-existence over nonnegative weights, derives the tight signed negative-mass lower bound `W ≤ 2·N` (`N / W ≥ 1/2`) attained by `codexSignedPR` at `(W = 16, N = 8)`, and enforces the five-way separation among distinct `14/5` CHSH objects while keeping Hilbert / Tsirelson attainment explicitly `OPEN`. All `15` public theorems compile in [lean4/GenesisAtlas/Ch06_SignedBell.lean](lean4/GenesisAtlas/Ch06_SignedBell.lean) (`0 sorry`, `0 Classical.choice`, `0` custom `axiom` declarations), paired with exact `Fraction` controls in [code/controls/chunk3_foc_bell_controls.py](code/controls/chunk3_foc_bell_controls.py).

### 6.1 Finite Integer CHSH Inequality `|S| ≤ 2·W` (`GCA-C6-01`)

- **`Claim ID` & `Status`:** `GCA-C6-01` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Arbitrary nonnegative weight map `w : Assign → Nat` over `Assign = Bool⁴` and correlation terms `corrE00..E11`, `chshTerm`.
- **`Lean / Code Receipt`:** [Ch06_SignedBell.lean](lean4/GenesisAtlas/Ch06_SignedBell.lean) — `chshTerm_pm_two` (`[]`), `finite_chsh_bound` (`[propext, Quot.sound]`), `sumWeighted_chshTerm_decomp` (`[propext, Quot.sound]`).
- **`Obstructed Inference / Countermodel`:** Every deterministic 4-tuple takes `±2`, bounding any nonnegative linear combination linearly in `[-2·W, +2·W]`.
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §8 (`Self-Prompt 3`) & `EmpiricalModel.lean`.

### 6.2 PR-Box Local Consistency vs. Global Nonnegative Refusal (`GCA-C6-02`)

- **`Claim ID` & `Status`:** `GCA-C6-02` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Positive total nonnegative weight `0 < sumWeights w allAssigns` realizing `(M, M, M, -M)`.
- **`Lean / Code Receipt`:** [Ch06_SignedBell.lean](lean4/GenesisAtlas/Ch06_SignedBell.lean) — `pr_box_locally_consistent` (`[]`), `pr_box_no_global_distribution` (`[propext, Quot.sound]`).
- **`Obstructed Inference / Countermodel`:** Each single pair context (`E00..E11`) is individually realizable, yet no nonnegative global table hits `(M, M, M, -M)` because `finite_chsh_bound` forces `4·M ≤ 2·M`.
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §8 & `grok_passes_5_plus_results.md` §2.

### 6.3 Signed Positive/Negative Part Decomposition (`GCA-C6-03`)

- **`Claim ID` & `Status`:** `GCA-C6-03` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Arbitrary signed weight map `v : Assign → Int` split via `intPosPart` and `intNegPart`.
- **`Lean / Code Receipt`:** [Ch06_SignedBell.lean](lean4/GenesisAtlas/Ch06_SignedBell.lean) — `int_pos_sub_neg`, `sumInt_eq_pos_sub_neg`, `sumSignedWeighted_eq_pos_sub_neg`, `sumSignedWeighted_chshTerm_decomp` (all `[propext, Quot.sound]`).
- **`Obstructed Inference / Countermodel`:** Signed combinations factor algebraically into two nonnegative CHSH tables (`W_+` and `W_-`) subtracting linearly.
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §8.

### 6.4 Sharp Signed PR Negative-Mass Lower Bound `W ≤ 2·N` (`GCA-C6-04`)

- **`Claim ID` & `Status`:** `GCA-C6-04` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:**
  - **Task:** Realize the PR-box correlators `(W, W, W, -W)` with total signed mass `sumInt v allAssigns = W` (`W : Nat`).
  - **Comparison Class:** All signed weight functions `v : Assign → Int`.
  - **Cost Measure:** Negative mass `N = sumWeights (fun σ => intNegPart (v σ)) allAssigns`.
- **`Lean / Code Receipt`:** [Ch06_SignedBell.lean](lean4/GenesisAtlas/Ch06_SignedBell.lean) — `pr_box_signed_negative_mass_lower_bound` (`[propext, Quot.sound]`).
- **`Obstructed Inference / Countermodel`:** Combining `W = W_+ - N` with `4·W ≤ 2·(W_+ + N)` forces `W ≤ 2·N` (`N / W ≥ 1/2`); dropping positivity or signed consistency changes the PR-box task.
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §8 (`Codex Prompt 10`).

### 6.5 Tightness Witness `codexSignedPR` (`W = 16`, `N = 8`) (`GCA-C6-05`)

- **`Claim ID` & `Status`:** `GCA-C6-05` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Explicit signed table `codexSignedPR σ = 1 + chshTerm σ` on `Assign`.
- **`Lean / Code Receipt`:** [Ch06_SignedBell.lean](lean4/GenesisAtlas/Ch06_SignedBell.lean) — `pr_box_signed_negative_mass_tight` (`[]`); Python verification `test_signed_bell_negative_mass_and_five_14_5_separation` in [test_chunk3_foc_bell.py](code/tests/test_chunk3_foc_bell.py).
- **`Obstructed Inference / Countermodel`:** `codexSignedPR` takes `+3` on 8 rows and `-1` on 8 rows, achieving `W = 16`, `N = 8`, `2·N = W`, and PR-box correlators `(16, 16, 16, -16)`, showing the lower bound `W ≤ 2·N` is sharp.
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §8 (`pr_box_signed_negative_mass_tight`).

### 6.6 Five-Way Separation of `14/5` CHSH Objects & Open Tsirelson Boundary (`GCA-C6-06`)

- **`Claim ID` & `Status`:** `GCA-C6-06` — `DERIVED_CONSTRUCTIVE` (distinctness & integer checks); Hilbert/Tsirelson attainment stays `OPEN`.
- **`Holds On (Terms)`:** Scaled denominator-`10` tuples `q2Tuple10 = (6, 6, 8, -8)`, `isoTuple10 = (7, 7, 7, -7)`, `sec1911Tuple10 = (8, 8, 8, -4)`, `wignerTuple10 = (6, 8, 8, -6)`, plus cleared integer comparisons `14 > 2*5` and `14*14 < 8*25`.
- **`Lean / Code Receipt`:** [Ch06_SignedBell.lean](lean4/GenesisAtlas/Ch06_SignedBell.lean) — `chsh_14_5_gt_classical`, `chsh_14_5_lt_tsirelson_sq`, `five_14_5_tuples_share_score`, `five_14_5_tuples_pairwise_distinct` (all `[]`); Python `Fraction` control `test_signed_bell_negative_mass_and_five_14_5_separation` (`16` positive Q2 cells `p = (1 + x*y*E)/4`).
- **`Obstructed Inference / Countermodel`:** Sharing score `14/5` (`28/10`) does not identify the five objects (`five_14_5_tuples_pairwise_distinct`), and scoring below `2√2` does not construct Hilbert operators or discharge Tsirelson attainment (`GEN-WDP-O04` and Chapter 19 remain `OPEN`).
- **`Provenance & Boundary Link`:** Reconstructs `grok_passes_5_plus_results.md` §1 (`Bell and the rational witness`) & Table B of [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md).

---

## Chapter 7 — Authorization Incompleteness, Capability Triad & Open-Terms Depth

Chapter 7 formalizes report-only authorization inadequacy, class-relative terminalization (`AIT-G5c`), the exact four-resource finite-memory agent capability boundary (`2 < n ∧ gate = true ∧ 2 ≤ b.slots ∧ 1 ≤ t`), open-terms unbounded history protocols (`HistoryInterface`), and the three-way separation of `Know`, `Accomplish`, and `Justifiably Certify`. Formal claims compile in [lean4/GenesisAtlas/Ch07_AuthTriadOpenTerms.lean](lean4/GenesisAtlas/Ch07_AuthTriadOpenTerms.lean) (`46` public theorems: `18` `[]`, `17` `[propext]`, `11` `[propext, Quot.sound]`, `0 sorry`, `0` custom `axiom`s, `0 Classical.choice` under pinned `v4.33.0`), paired with finite Python controls in [code/controls/chunk4_auth_wdp_controls.py](code/controls/chunk4_auth_wdp_controls.py).

### 7.1 Report-Only Authorization Incompleteness & Class-Relative Terminalization (`GCA-C7-01`)

- **`Claim ID` & `Status`:** `GCA-C7-01` — `DERIVED_CONSTRUCTIVE` (`AIT-G5c`); `OWE-4264` & `TFQ-0330` stay `OPEN`.
- **`Holds On (Terms)`:** Arbitrary `report : Proposal → Report`, `valid : Proposal → Bool` (`FactorsThrough`, `Adequate`) for report factoring; `NoTotalDecider allowed valid`, `allowed (acceptanceBit terminalize)`, `AcceptanceSound`, `RejectionSound`, and `TerminalClosed` for `AuthorizationTerminal` (`authorized | rejected | unresolved`).
- **`Lean / Code Receipt`:** [Ch07_AuthTriadOpenTerms.lean](lean4/GenesisAtlas/Ch07_AuthTriadOpenTerms.lean) — `total_authorization_requires_adequacy`, `split_fiber_blocks_total_authorization`, `self_receipt_splits_validity`, `self_receipt_blocks_authorization`, `complete_receipt_decides_toy_contract`, `closed_two_sided_terminalization_is_acceptance_complete` (`[]`), `acceptance_bit_true_iff`, `acceptance_bit_decides_of_sound_complete`, `no_total_decider_blocks_sound_complete_authorization`, `no_total_decider_blocks_closed_two_sided_terminalization`, `finite_closed_terminalizer_remains_possible` (`[propext]`); Python witness in [test_chunk4_auth_wdp.py](code/tests/test_chunk4_auth_wdp.py) (`test_auth_incompleteness_exact_agent_grid_and_replay_defeat`).
- **`Obstructed Inference / Countermodel`:** `selfReceipt` collapses `Packet` onto `Unit`, blocking total authorization, while `completeReceipt` separates the toy contract (`finite_closed_terminalizer_remains_possible`); whenever `NoTotalDecider` holds on `allowed`, closed two-sided terminalization is blocked (`no_total_decider_blocks_closed_two_sided_terminalization`).
- **`Provenance & Boundary Link`:** Reconstructs `experiments/0_u0_u1_genesis_results/authorization_incompleteness/` and preserves `OWE-4264` / `TFQ-0330` `OPEN` in [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md).

### 7.2 Exact Four-Resource Agent Capability Boundary & Replay Defeat (`GCA-C7-02`)

- **`Claim ID` & `Status`:** `GCA-C7-02` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:**
  - **Task:** Compute `exactNeed authNeed` (`pubCheck x.1 && x.2`) across all `AgentWorld = BitPair × Bool` states on `agentArena n gate` or `replayArena v n`.
  - **Comparison Class:** Finite-memory scheduled `Candidate (agentArena n gate) b t Bool` programs (equivalently unrolled to `ReplyTree`).
  - **Cost Measure / Resource Tuple:** `(n, gate, b.slots, t)` where `2 < n`, `gate = true`, `2 ≤ b.slots`, and `1 ≤ t`.
- **`Lean / Code Receipt`:** [Ch07_AuthTriadOpenTerms.lean](lean4/GenesisAtlas/Ch07_AuthTriadOpenTerms.lean) — `padTree_runs`, `drive_bisim`, `same_under_bisim`, `decodeBool_encode`, `idleSched_mem`, `agent_replay_no_grant` (`[]`), `unroll_runs`, `no_call_collision`, `disturb_schedule_no_xor`, `agent_requires_call`, `agent_access_wins` (`[propext]`), `agent_sealed_bisim`, `agent_no_grant`, `agent_requires_memory`, `agent_exact_boundary` (`[propext, Quot.sound]`); Python `16`-cell grid & negative controls in `test_auth_incompleteness_exact_agent_grid_and_replay_defeat`.
- **`Obstructed Inference / Countermodel`:** Dropping any one of `2 < n`, `gate = true`, `2 ≤ b.slots`, or `1 ≤ t` defeats every candidate (`(3, True, 2, 1)` only), and constant-value oracle replay (`replayArena v n`) defeats all candidates (`0` winners across the `16`-cell grid for both `v = false` and `v = true`).
- **`Provenance & Boundary Link`:** Reconstructs `ASI/OpenTerms.lean` (`agent_exact_boundary`, `agent_replay_no_grant`) & `gemini/jeremys_insanity.lean` §11 (`disturb_schedule_no_xor`).

### 7.3 Open-Terms History Interfaces & Persistent Step-Invariant Inability (`GCA-C7-03`)

- **`Claim ID` & `Status`:** `GCA-C7-03` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Unbounded `HistoryInterface`, `WorldSource I`, `OpenPolicy I Y`, `AgreeDepth E F d h`, and `StepInvariant E F R`.
- **`Lean / Code Receipt`:** [Ch07_AuthTriadOpenTerms.lean](lean4/GenesisAtlas/Ch07_AuthTriadOpenTerms.lean) — `runOpen_zero`, `runOpen_succ`, `agree_all_depths` (`[]`), `same_decision_of_agree`, `answer_unique`, `persistent_inability` (`[propext]`).
- **`Obstructed Inference / Countermodel`:** Whenever `f x ≠ f y` and `StepInvariant (E x) (E y) R` holds at `h`, no unbounded `OpenPolicy` can terminate differently on `E x` and `E y` at any finite depth (`¬ RecoversAtAnyDepth E h f`).
- **`Provenance & Boundary Link`:** Reconstructs `ASI/OpenTerms.lean` (`persistent_inability`).

### 7.4 Open-Future Non-Certifiability & Exact Address-Exhaustion Threshold (`GCA-C7-04`)

- **`Claim ID` & `Status`:** `GCA-C7-04` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:**
  - **Task:** Soundly certify `witnessExhausted m` on `witnessSource none b` by step `D` (`runOpen (witnessSource none b) p D [] = some true`).
  - **Comparison Class:** `OpenPolicy witnessProtocol Bool` policies satisfying `WitnessSound A p`.
  - **Cost Measure / Horizon Bound:** Query depth `D` (`h.length + d ≤ n` on open addresses `n : Nat`).
- **`Lean / Code Receipt`:** [Ch07_AuthTriadOpenTerms.lean](lean4/GenesisAtlas/Ch07_AuthTriadOpenTerms.lean) — `no_finite_certificate_of_open_alternatives` (`[propext]`), `witness_sealed_blind`, `witness_same_prefix`, `witness_retrieve`, `witness_eventually_reads`, `witness_cannot_certify_exhaustion`, `inspect_silent`, `inspect_live`, `witness_exhaustion_by_D_iff` (`[propext, Quot.sound]`); Python `test_open_terms_exhaustion_threshold_and_capability_triad` (`D = 3`, hidden `3` mimics silent until `D` rises to `4`).
- **`Obstructed Inference / Countermodel`:** Without a bounded cutoff `∀ n, A n → n < D`, any sound certificate on `witnessSource none b` fails at every depth `d` because address `some d` matches the silent prefix up to depth `d` while revealing `b` at depth `d + 1`.
- **`Provenance & Boundary Link`:** Reconstructs `ASI/OpenTerms.lean` (`witness_exhaustion_by_D_iff`).

### 7.5 Separating `Know` vs. `Accomplish` vs. `Justifiably Certify` (`GCA-C7-05`)

- **`Claim ID` & `Status`:** `GCA-C7-05` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** `triadSys` (`readLeft | readRight | setTarget u v`), `steerTo u v`, `VerifierSound verify`, and `VerifierComplete verify send` inspecting `w.1` without independent `w.2` grounding.
- **`Lean / Code Receipt`:** [Ch07_AuthTriadOpenTerms.lean](lean4/GenesisAtlas/Ch07_AuthTriadOpenTerms.lean) — `know_without_certify_gap` (`[]`), `accomplish_target_without_knowing_prestate`, `certify_succeeds_with_anchored_witness` (`[propext]`); Python check in `test_open_terms_exhaustion_threshold_and_capability_triad`.
- **`Obstructed Inference / Countermodel`:** `steerTo u v` sets every initial `BitPair` to `(u, v)` in one step while `ReplyTree` still fails `pairXor`; conversely, no `verify : Bool → Msg → Bool` reading only `w.1` is both sound and complete for `w.2 = true`, whereas anchored `anchoredCheck w (Prod.snd w)` closes both.
- **`Provenance & Boundary Link`:** Reconstructs `ASI/OpenTerms.lean` §4 (`CapabilityTriad`).

### 7.6 Action-Coupled vs. Inert Self-Certification & Chunk 4 `#print axioms` Discipline (`GCA-C7-06`)

- **`Claim ID` & `Status`:** `GCA-C7-06` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Binary self-prediction loop `c = true ↔ post x c = true` under `postCoupledBit _ c = !c` vs. `postInertBit x _ = x`, plus `#print axioms` audit in [Audit_AllAxioms.lean](lean4/GenesisAtlas/Audit_AllAxioms.lean).
- **`Lean / Code Receipt`:** [Ch07_AuthTriadOpenTerms.lean](lean4/GenesisAtlas/Ch07_AuthTriadOpenTerms.lean) — `action_coupled_self_certification_blocked`, `inert_self_certification_succeeds` (both `[]`); Python `coupled_solution_count = 0` vs. `inert_solutions = {False: [False], True: [True]}`.
- **`Obstructed Inference / Countermodel`:** Action-coupled predictions have zero Boolean fixed points (`¬ ∃ c, c = true ↔ !c = true`), blocking unguarded self-certification even where passive `postInertBit` succeeds.
- **`Provenance & Boundary Link`:** Reconstructs `ASI/OpenTerms.lean` (`action_coupled_self_certification_blocked`) and enforces clean `#print axioms` hygiene across Ch. 1–7.

---

## Chapter 8 — Direct Typed Interface into the Witnessed Difference Programme (`06_wdp`)

Chapter 8 specifies the machine-checked typed boundary handed from the reconstructed Genesis arc directly to `dag/derivations/06_wdp`: `WD2` Moore-machine horizon equivalence, `WDP-CH14`/`CH15` five-field institutional packets, the exact `GEN-WDP-73` bounded arena census (`29,771`), `TFQ-0581` affine abstention and linear covering bound (no fabricated ceiling), `TFQ-0570` / `TFQ-0566` / `TFQ-0555` antisymmetry controls, and explicit `openObligation` frontier preservation. Formal claims compile in [lean4/GenesisAtlas/Ch08_WdpInterface.lean](lean4/GenesisAtlas/Ch08_WdpInterface.lean) (`22` public theorems: `14` `[]`, `2` `[propext]`, `6` `[propext, Quot.sound]`, `0 sorry`, `0` custom `axiom`s, `0 Classical.choice` under pinned `v4.33.0`), and all `255` theorems across `Ch01`–`Ch08` pass [Audit_AllAxioms.lean](lean4/GenesisAtlas/Audit_AllAxioms.lean) under `v4.33.0` (`-DwarningAsError=true`).

### 8.1 `WD2` Finite Moore-Machine Horizon Relations & Factored Reports (`GCA-C8-01`)

- **`Claim ID` & `Status`:** `GCA-C8-01` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Deterministic `MooreMachine S A O` with observation `obs`, step `step`, and length-bounded word relation `Related M n x y` for words `w.length ≤ n`.
- **`Lean / Code Receipt`:** [Ch08_WdpInterface.lean](lean4/GenesisAtlas/Ch08_WdpInterface.lean) — `related_refl`, `related_symm`, `related_trans`, `related_mono`, `word_kernel_agreement`, `factored_report_preserves_related`, `unfactored_report_splits_r0` (all `[]`).
- **`Obstructed Inference / Countermodel`:** `Related M n` forms an equivalence relation nested monotonically in horizon `n`, and any readout factoring through `M.obs` respects `Related M n`, whereas an identity state probe on `unfactored_report_splits_r0` separates `false` and `true` despite `Related M 0 false true`.
- **`Provenance & Boundary Link`:** Reconstructs `dag/derivations/06_wdp` `WD2` finite operational relation interface.

### 8.2 `WDP-CH14`/`CH15` Institutional Authority Five-Tuple & Refusal Chain (`GCA-C8-02`)

- **`Claim ID` & `Status`:** `GCA-C8-02` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Five-field institutional `AuthorityPacket` `(receipt, jurisdiction, perm, proc, appeal)` (distinct from Chapter 2's `(D, F, I, U, Q)` regime tuple) and presentation map `q : X → P`, `out : P → Y`.
- **`Lean / Code Receipt`:** [Ch08_WdpInterface.lean](lean4/GenesisAtlas/Ch08_WdpInterface.lean) — `same_presentation_same_output`, `four_step_authority_refusal_chain` (both `[]`).
- **`Obstructed Inference / Countermodel`:** Single presentation equality `q x = q y` collapses any observer output `out (q x) = out (q y)`, and four explicit packets step distinctly across `receipt -> proc -> perm -> appeal` so witness-only status does not authorize standing.
- **`Provenance & Boundary Link`:** Reconstructs `dag/derivations/06_wdp/tfq_0588_wdp_ch11_intersubjective_presentation_descent.md` and `WDP-CH14`/`WDP-CH15`.

### 8.3 `GEN-WDP-73` Bounded Combinatorial Arena Census (`29,771`) (`GCA-C8-03`)

- **`Claim ID` & `Status`:** `GCA-C8-03` — `DERIVED_CONSTRUCTIVE` / `FINITE_CONTROL`.
- **`Holds On (Terms)`:** Recursive Pascal identity `chooseNat` summing `1 + 15 + 495 + 4 * chooseNat 22 4`.
- **`Lean / Code Receipt`:** [Ch08_WdpInterface.lean](lean4/GenesisAtlas/Ch08_WdpInterface.lean) — `gen_wdp_73_arena_count` (`[]`); Python `math.comb` check in [test_chunk4_auth_wdp.py](code/tests/test_chunk4_auth_wdp.py) (`test_wdp_interface_gen_wdp_73_tfq0581_and_tfq0555`, `gen_wdp_73_count = 29771`).
- **`Obstructed Inference / Countermodel`:** Fixes the exact finite combinatorics of the `GEN-WDP-73` arena scan without extrapolating beyond its bounded family.
- **`Provenance & Boundary Link`:** Reconstructs `GEN-WDP-73` combinatorial census anchored in [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md).

### 8.4 `TFQ-0581` Thickened Affine Abstention & Linear Covering Inequality (`GCA-C8-04`)

- **`Claim ID` & `Status`:** `GCA-C8-04` — `DERIVED_CONSTRUCTIVE` (linear `L ≤ N · (2·eps)` only); quadratic/ceiling `N^2` claims remain `REFUTED`.
- **`Holds On (Terms)`:**
  - **Task:** Classify integer probe `y : Int` or cover span `L : Int` using `N : Nat` thickened affine cells of width `cellWidth ≤ 2 * eps`.
  - **Comparison Class:** `classifyThickenedAffine c0 c1 eps y` (`Int` decision windows `y ≤ c0 + eps ∧ y < c1 - eps` vs. `c1 - eps ≤ y ∧ c0 + eps < y`, else `.abstainNoRule`).
  - **Cost Measure / Covering Bound:** Total covered span `L ≤ (N : Int) * (2 * eps)`.
- **`Lean / Code Receipt`:** [Ch08_WdpInterface.lean](lean4/GenesisAtlas/Ch08_WdpInterface.lean) — `thickened_affine_far_exterior_decided` (`[]`), `thickened_affine_dyadic_covering_bound` (`[propext]`), `thickened_affine_decide0_sound`, `thickened_affine_decide1_sound`, `thickened_affine_boundary_abstains` (all `[propext, Quot.sound]`); Python `test_wdp_interface_gen_wdp_73_tfq0581_and_tfq0555` (`far_left="decide0"`, `sep_gap="abstainNoRule"`, `far_right="decide1"`, `overlap_mid="abstainNoRule"`).
- **`Obstructed Inference / Countermodel`:** Far-exterior separation holds on `y ≤ c0 + eps` when `c0 + 2*eps < c1`, boundary/overlap points abstain to `.abstainNoRule`, and union-bound covering scales linearly (`L ≤ N·(2·eps)`) without claiming `N^2` ceiling capacity (`slice_1_tfq_0581_covering_bound.md`).
- **`Provenance & Boundary Link`:** Reconstructs `documentation/grok_passes/slice_1_tfq_0581_covering_bound.md` (not present in this checkout) and Table B of [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md).

### 8.5 `TFQ-0570` Jurisdiction Split, `TFQ-0566` Irreflexive Cut & `TFQ-0555` Antisymmetry (`GCA-C8-05`)

- **`Claim ID` & `Status`:** `GCA-C8-05` — `DERIVED_CONSTRUCTIVE` (with `TFQ-0570` constant-true firewall preserved).
- **`Holds On (Terms)`:** `ReceiptStandingModel` (`modelWithStanding` vs. `modelWithoutStanding`), `[DecidableEq X]` observer test `(· == x)`, and `antisymExcess e x y = e x y - e y x` on `Fin 3 → Fin 3 → Int`.
- **`Lean / Code Receipt`:** [Ch08_WdpInterface.lean](lean4/GenesisAtlas/Ch08_WdpInterface.lean) — `receipt_verification_independent_of_jurisdiction`, `irrefl_cut_iff_observer_separates` (`[]`), `antisym_excess_loop_zero`, `antisym_excess_skew`, `antisym_excess_raising_is_coboundary` (`[propext, Quot.sound]`), `carrier_identification_breaks_same23_loop` (`[propext]`); Python exact edge-raising & broken-loop (`1`) controls in `test_wdp_interface_gen_wdp_73_tfq0581_and_tfq0555`.
- **`Obstructed Inference / Countermodel`:** Constant-true receipt validators (`modelWithStanding` vs. `modelWithoutStanding`) remain indistinguishable on digests despite opposite jurisdiction/appeal fields (`TFQ-0570`); raising scalar node potentials changes `antisymExcess` only by the exact coboundary `2*(g x - g y)` (`0` around `C3`), whereas identifying two nodes directly (`eIdent 0 1 = 1`) yields non-zero cycle excess (`TFQ-0555`).
- **`Provenance & Boundary Link`:** Reconstructs `TFQ-0570`, `TFQ-0566`, and `TFQ-0555` fences in Table A & B of [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md).

### 8.6 Explicit Open-Frontier Handoff Register (`GEN-WDP-O01..O05`, `OWE-*`) (`GCA-C8-06`)

- **`Claim ID` & `Status`:** `GCA-C8-06` — `OPEN` (typed boundary preservation).
- **`Holds On (Terms)`:** Closed inductive `FrontierId` enumeration of the `13` un-discharged obligations mapped by `frontierStatusOf : FrontierId → FrontierStatus` to `.openObligation`.
- **`Lean / Code Receipt`:** [Ch08_WdpInterface.lean](lean4/GenesisAtlas/Ch08_WdpInterface.lean) & [Audit_AllAxioms.lean](lean4/GenesisAtlas/Audit_AllAxioms.lean) — `all_frontier_items_remain_open` (`[]`); Python count `frontier_count = 13` in `test_wdp_interface_gen_wdp_73_tfq0581_and_tfq0555`.
- **`Obstructed Inference / Countermodel`:** None of `owe05`, `glyphSpellingBridge` (`S(2)->S(3)`), `seeds15Partial`, `genWdpO01..O05`, `owe06Window`, `owe4264`, `tfq0330`, `owe350`, or `r7Img10` is discharged inside Chapters 1–8; each stays typed `.openObligation` at the WDP handoff interface.
- **`Provenance & Boundary Link`:** Ties Chapters 1–8 directly to Table C of [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md) (`GEN-WDP-O01..O05`, `OWE-05`, `OWE-06`, `OWE-350`, `OWE-4264`, `TFQ-0330`, `R7`/`IMG-10`).

---

## Appendices & Cutover Custody

- **Worked Examples:** [docs/worked_examples_appendix.md](docs/worked_examples_appendix.md) — tabular index pairing finite Python control outputs across Chapters 1–8 with their compiled Lean 4 modules.
- **Cutover & Caller Retirement Runbook:** [docs/cutover_runbook.md](docs/cutover_runbook.md) — post-review sequence covering the `354` `editable_active` paths in [docs/caller_impact_audit.tsv](docs/caller_impact_audit.tsv), non-mutation fences for `34` `frozen_or_hash_locked` paths, legacy removal over the `2,537` rows in [docs/provenance_crosswalk.tsv](docs/provenance_crosswalk.tsv), and legacy `test_witness_tower.py` disposition.
- **Automated Verification Entrypoints:** [code/verify_lean4_atlas.py](code/verify_lean4_atlas.py) (`leanprover/lean4:v4.33.0` + `--also-v435`), [code/verify_atlas_bindings.py](code/verify_atlas_bindings.py) (`48`/`255`/`16`/`13` 1-to-1 checks + [test_atlas_bindings.py](code/tests/test_atlas_bindings.py)), and [code/verify_chunk0_custody.py](code/verify_chunk0_custody.py).

---

## Claim Hygiene Summary

1. **What it supports:** Constructive Lean 4 compilation (`leanprover/lean4:v4.33.0`, `-DwarningAsError=true`) of all `255` public theorems across [Ch01_GroundAndDiff.lean](lean4/GenesisAtlas/Ch01_GroundAndDiff.lean) (`33`), [Ch02_FibersAndU1.lean](lean4/GenesisAtlas/Ch02_FibersAndU1.lean) (`35`), [Ch03_SnMssnCapacity.lean](lean4/GenesisAtlas/Ch03_SnMssnCapacity.lean) (`51`), [Ch04_HorizonAndEndogenous.lean](lean4/GenesisAtlas/Ch04_HorizonAndEndogenous.lean) (`17`), [Ch05_ObstructionAndGluing.lean](lean4/GenesisAtlas/Ch05_ObstructionAndGluing.lean) (`36`), [Ch06_SignedBell.lean](lean4/GenesisAtlas/Ch06_SignedBell.lean) (`15`), [Ch07_AuthTriadOpenTerms.lean](lean4/GenesisAtlas/Ch07_AuthTriadOpenTerms.lean) (`46`), and [Ch08_WdpInterface.lean](lean4/GenesisAtlas/Ch08_WdpInterface.lean) (`22`); complete `#print axioms` census in [Audit_AllAxioms.lean](lean4/GenesisAtlas/Audit_AllAxioms.lean) (`0 Classical.choice`, `0 sorryAx`, `0` custom `axiom`s under pinned `v4.33.0`); `1-to-1` machine verification across `48` claims, `255` theorems, `16` Python chunk tests, `2` binding tests, and `13` register tokens; and documented worked examples + post-PR cutover runbook.
2. **What it does not support:** Modifying or deleting any of the `2,537` legacy files or `354` `editable_active` external callers before explicit human PR review/cutover approval, Hilbert/Tsirelson attainment in Chapter 6, CH11 Lean credit for `(0, 6, 4)`, `TFQ-0581` ceiling capacity, treating `markedAlpha`/`markedOmega` as the foundational `U₀ → U₁` passage, treating `NonZeroHomology1` as ordinary nonzero homology, treating `glyphCount` as a spelled glyph minimum, treating `WitnessTower` as forced progress, equating `eliminate` with folding/collapse, or discharging any `13` typed `.openObligation` frontier items (`owe05`, `glyphSpellingBridge`, `seeds15Partial`, `genWdpO01..O05`, `owe06Window`, `owe4264`, `tfq0330`, `owe350`, `r7Img10`) or the `ANA-000` admission/folding contract.
3. **Narrowest defensible claim:** On their stated `Terms`, the atlas establishes `GCA-C1-01..06` through `GCA-C8-01..06` across `255` Lean theorems (`0 Classical.choice` on pinned `v4.33.0`) and `18` Atlas Python unit tests — with Chapters 1–3 as the active core foundation (including four explicit boundary witnesses) and Chapters 4–8 in deferred scope — while preserving all `2,537` baseline legacy files untouched and keeping all open obligations and refutations intact.
4. **Next test needed:** Draft and test the `ANA-000` admission/folding contract (one explicit judgment, one transformation, and a witness of what survives or fails) before connecting `EvolutionStep` certificates into the first justified `S(n)` tower step.
