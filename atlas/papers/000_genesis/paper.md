# Omega Codex Cosmos Atlas: From `U0` Ground and Primitive Difference to the Witnessed Difference Programme

**AuthorityEffect:** None.
**Status:** Chunk 2 Active Draft (Chapters 1–4 implemented and machine-checked; Chapters 5–8 `[PLANNED: Chunks 3–4]`).
**Baseline Revision:** `origin/main` at `10f3346a48`; Chunk 1 merged at `2908430856`.
**Pinned Lean Toolchain:** `leanprover/lean4:v4.33.0` (`Init`-only; checked identically under `v4.33.0` and `v4.35.0` with `-DwarningAsError=true`).

---

## Abstract

This document recomposes the Omega Codex Genesis arc — from pre-differential ground `U0` and Primitive Difference `(X, D, Z)` through Pre-Genesis report fibers, `U1` regime separation, `S(n)` / `MSS-N` witness towers, Finite Obstruction Calculus, Signed Bell bounds, and Authorization Incompleteness into the typed handoff boundary of the Witnessed Difference Programme (`06_wdp`). Every result carries force only on its explicitly declared `Terms` (`holds_on` / `supplies_terms`), separates formal distinction, structural obstruction, operational specification, and performed witnessing, and states **(task, comparison class, cost measure)** on every minimum or lower bound. In Chunk 1, only Chapters 1–2 (`GCA-C1-01..06`, `GCA-C2-01..06`) are active; Chapters 3–8 stay `[PLANNED]` until Chunks 2–4, and all inherited open obligations stay explicitly `OPEN` in [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md) and [claim_ledger.md](claim_ledger.md).

---

## Executive Architecture Map (8 Chapters across Chunks 1–4)

| Chapter | Title & Scope | Chunk | Status |
| --- | --- | --- | --- |
| **Chapter 1** | Containerless Ground, `U0` Cut & Primitive Difference `(X, D, Z)` (`GCA-C1-01..06`) | `Chunk 1` | `IMPLEMENTED` ([Ch01_GroundAndDiff.lean](lean4/GenesisAtlas/Ch01_GroundAndDiff.lean)) |
| **Chapter 2** | Pre-Genesis Report Fibers, Homology & `U1` First Separation (`GCA-C2-01..06`) | `Chunk 1` | `IMPLEMENTED` ([Ch02_FibersAndU1.lean](lean4/GenesisAtlas/Ch02_FibersAndU1.lean)) |
| **Chapter 3** | `S(n)` Witness Tower, `MSS-N` Grammar & Sharp Capacity (`GCA-C3-01..06`) | `Chunk 2` | `IMPLEMENTED` ([Ch03_SnMssnCapacity.lean](lean4/GenesisAtlas/Ch03_SnMssnCapacity.lean)) |
| **Chapter 4** | Dynamic Horizon, One-Copy Complementarity & Endogenous Self-Improvement (`GCA-C4-01..06`) | `Chunk 2` | `IMPLEMENTED` ([Ch04_HorizonAndEndogenous.lean](lean4/GenesisAtlas/Ch04_HorizonAndEndogenous.lean)) |
| **Chapter 5** | Finite Obstruction Calculus, Multi-Observer Gluing & Cyclic Monodromy (`GCA-C5-*`) | `Chunk 3` | `[PLANNED: Chunk 3]` |
| **Chapter 6** | Signed Bell Reconstructions & Negative-Mass Bounds (`GCA-C6-*`) | `Chunk 3` | `[PLANNED: Chunk 3]` |
| **Chapter 7** | Authorization Incompleteness, Capability Triad & Open-Terms Depth (`GCA-C7-*`) | `Chunk 4` | `[PLANNED: Chunk 4]` |
| **Chapter 8** | Direct Typed Handoff into Witnessed Difference Programme (`06_wdp`) (`GCA-C8-*`) | `Chunk 4` | `[PLANNED: Chunk 4]` |

---

## Chapter 1 — The Containerless Ground, `U0` Cut & Primitive Difference `(X, D, Z)`

Chapter 1 separates raw byte ingress (`<>`), relational comparison `(X, D, Z)`, quotient obstruction under non-transitivity, minimal pointed irreflexivity (`D2` vs. `S2`), and the prose-only `U0` origin boundary. Formal claims compile in [lean4/GenesisAtlas/Ch01_GroundAndDiff.lean](lean4/GenesisAtlas/Ch01_GroundAndDiff.lean) (`32` public theorems, `0 sorry`, `0` custom `axiom` declarations, `0 Classical.choice`), paired with finite Python controls in [code/controls/chunk1_rungs01_controls.py](code/controls/chunk1_rungs01_controls.py).

### 1.1 `<>` Byte Ingress vs. Four-State Grammar (`GCA-C1-01`)

- **`Claim ID` & `Status`:** `GCA-C1-01` — `DERIVED_CONSTRUCTIVE` (four-state separation); `OWE-05` carrier-floor converse stays `OPEN`.
- **`Holds On (Terms)`:** The caller supplies `HostInput α`. Its constructors are `missing`, `emptyWord`, `literalMark`, and `declaredCarrier a`. Only the last supplies a value of type `α`.
- **`Lean / Code Receipt`:** [Ch01_GroundAndDiff.lean](lean4/GenesisAtlas/Ch01_GroundAndDiff.lean) — `missing_ne_emptyWord` (`[]`), `literalMark_ne_emptyWord` (`[]`), `bare_literal_no_carrier_element` (`[]`); Python witness in [test_chunk1_rungs01.py](code/tests/test_chunk1_rungs01.py) (`test_angle_bracket_four_states_separate`).
- **`Obstructed Inference / Countermodel`:** Reading raw `<>` bytes as automatically inhabiting a pair or occurrence carrier is blocked; `parse_angle_bracket_four_states("<>")` returns `("literal_mark", ())` with an empty occurrence tuple.
- **`Provenance & Boundary Link`:** Reconstructs `WDP-P000-001` / `CLAIM-MSSN-001` / `PGM-001` and respects the active `OWE-05` (`inscription_underdetermines_floor`) fence in [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md).

`parseMark` assigns a separate token to each constructor. The literal yields `markPacket`. The theorem `bare_literal_no_carrier_element` pairs that equation with the fact that any two values of `Unit` are equal. The Python parser checks the raw-string interface.

### 1.2 Local Relational `(X, D, Z)` Vocabulary (`GCA-C1-02`)

- **`Claim ID` & `Status`:** `GCA-C1-02` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Parties supply `(X : Type)`, difference map `D : X -> X -> R`, zero predicate `Z : R -> Prop`, and an offer predicate `against : X → Prop` for `Somethingness` and `Nothingness`. The separation lemma requires diagonal zero at the named endpoint `x`.
- **`Lean / Code Receipt`:** [Ch01_GroundAndDiff.lean](lean4/GenesisAtlas/Ch01_GroundAndDiff.lean) — `noSameness_ne_local` (`[]`), `singleton_nonzero_self` (`[propext]`), `sameness_does_not_entail_eq` (`[]`), `distinct_results_can_count_as_nothing` (`[]`), `empty_offer_yields_neither` (`[]`), `alternatives_change_verdict` (`[propext]`), `nothingness_pairwise_of_symm_trans` (`[]`), `nothingness_iff_no_somethingness_of_stable` (`[]`).
- **`Obstructed Inference / Countermodel`:**
  1. Dropping diagonal zero leaves non-sameness without `x ≠ y` (`singleton_nonzero_self`).
  2. Diagonal zero at `x` gives `¬ Sameness D Z x y → x ≠ y` (`noSameness_ne_local`). The Boolean example `sameness_does_not_entail_eq` gives distinct endpoints that count as the same.
  3. Empty `against` yields neither `Nothingness` nor `Somethingness` (`empty_offer_yields_neither`); the reverse implication uses an inhabited offer and double-negation stability to derive `Nothingness` from `¬ Somethingness` (`nothingness_iff_no_somethingness_of_stable`).
- **`Provenance & Boundary Link`:** Mirrors active `fm/lean/DifferenceVocabulary.lean` and Table B of [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md).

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
- **`Holds On (Terms)`:** Committed artifacts [000_u0_eschaton/decision_memory/receipt.json](000_u0_eschaton/decision_memory/receipt.json) (`15` prior histories) and [000_u0_eschaton/decision_memory/reference_review.json](000_u0_eschaton/decision_memory/reference_review.json) (`wrong_reference` added, `16` total), classifying write effects by `effect ∈ {"APPLIED", "ACK_MISSING"}`.
- **`Lean / Code Receipt`:** Python census [chunk1_rungs01_controls.py](code/controls/chunk1_rungs01_controls.py) `check_u0_decision_memory_census` verified by [test_chunk1_rungs01.py](code/tests/test_chunk1_rungs01.py) (`test_u0_decision_memory_real_census_and_sensitivity`): `16` histories total, `13` `"Verified"`, `4` Verified writes (`concern_only`, `current`, `liv_reendorses`, `missing_ack`), `9` Verified non-writes (`question_revision` stays `REVISION_REQUIRED`), yielding `36` unordered disagreeing Verified pairs (`4 × 9`).
- **`Obstructed Inference / Countermodel`:** Reclassifying `ACK_MISSING` drops Verified writes to `3` and disagreeing pairs to `30` (`test_u0_decision_memory_real_census_and_sensitivity`). Separately, writing `0` already adds a comparison, so any formal cut inside unwritten awareness (`U0` quiet `"I am"`) oversteps this formal layer and remains `OPEN`.
- **`Provenance & Boundary Link`:** Reconciles Grok Pass `grok_passes_0-4_results.md` §2 Pass 1 (`Decision memory census` and `Quiet "I am"` rows) directly against on-disk JSON bytes.

---

## Chapter 2 — Pre-Genesis Report Fibers, Homology Retraction & `U1` First Separation

Chapter 2 formalizes when an answer descends through a report (`FactorsOnImage`), replaces historical `Classical.choice` extraction on finite domains with constructive search, contrasts homological cycle survival under chain retraction against edge attachment erasure, establishes the constructive cost-2 unary minimum `(2, 1)` on the `U1` 5-field `(D, F, I, U, Q)` regime, separates asymmetric `(2, 1)` from symmetric `(3, 2)` exchange, and pins `BypassContact` occasion-bound warranting. All `34` Lean theorems live in [lean4/GenesisAtlas/Ch02_FibersAndU1.lean](lean4/GenesisAtlas/Ch02_FibersAndU1.lean) with zero `Classical.choice` and zero `sorry`.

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

- **`Claim ID` & `Status`:** `GCA-C2-02` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Two `ChainComplex1` records have maps `d2` and `d1` with `d1 (d2 b) = zero0`. Both maps in `ChainRetraction1` commute with the boundaries and preserve the specified zeros. Their composite is the identity in degree one.
- **`Lean / Code Receipt`:** [Ch02_FibersAndU1.lean](lean4/GenesisAtlas/Ch02_FibersAndU1.lean) — `retraction_injective_on_cycles` (`[]`), `retraction_preserves_nonzero_homology` (`[]`), `attachment_kills_cycle_keeping_names` (`[]`).
- **`Obstructed Inference / Countermodel`:** A degree-one cycle outside the image of `d2` retains that property under inclusion. In `openLoopComplex`, degree two is `Empty`. In `filledLoopComplex`, degree two is `Int` and `d2` is the identity. The degree-one element `1` becomes a boundary. Both examples use `Int` in degrees zero and one.
- **`Provenance & Boundary Link`:** Reconstructs `E-07`, `WDP-P001-007..013`, and the Betti `(1,1) -> (1,0,0)` cycle-filling boundary without adding any ungrounded cyclotomic/category claim.

### 2.3 `U1` 5-Field `(D, F, I, U, Q)` Regime & Cost-1 Insufficiency on `R2L` (`GCA-C2-03`)

- **`Claim ID` & `Status`:** `GCA-C2-03` — `DERIVED_CONSTRUCTIVE` (exact minimum under bounded comparison class).
- **`Holds On (Terms)`:**
  - **Task:** Separate the initial collapsed pair `(0, 1)` on `R2L = ⟨data := 2, forms := [], insts := [], rules := [], reqs := [(0, 1)]⟩`.
  - **Comparison Class:** Sequences `δ : List Item` over `{newDatum, newForm a (a ≥ 1), newInst f args, newRuleAll f}` valid under `validResponse R2L 0 1 δ`.
  - **Cost Measure:** Item count `mu1 δ = δ.length`.
- **`Lean / Code Receipt`:** [Ch02_FibersAndU1.lean](lean4/GenesisAtlas/Ch02_FibersAndU1.lean) — `no_insts_no_separation` (`[propext]`), `applyDelta_single` (`[propext]`), `applyDelta_pair` (`[propext, Quot.sound]`), `cost1_insufficient_R2L` (`[propext]`), `validResponse_R2L` (`[propext]`), `reversed_order_fails` (`[propext]`); Python check over the bounded item menu in [test_chunk1_rungs01.py](code/tests/test_chunk1_rungs01.py) (`test_u1_r2l_minimality_and_mutation_controls`).
- **`Obstructed Inference / Countermodel`:** Zero 1-item deltas yield a separable state on `R2L` (`cost1_insufficient_R2L`), because `newInst` cannot precede `newForm` (`reversed_order_fails`), and states with `insts = []` cannot separate `(0, 1)` (`no_insts_no_separation`). The dependency census for `applyDelta_pair` lists `propext` and `Quot.sound`.
- **`Provenance & Boundary Link`:** Reconstructs `E-03` / `WDP-P000-007` and `003_u1_genesis/lean4/Derivation/Minimality.lean`.

### 2.4 Cost-2 Unary Minimum `(2, 1)`, Datum-Swap Iso, Binary Responses `(2, 2)` & Erasure (`GCA-C2-04`)

- **`Claim ID` & `Status`:** `GCA-C2-04` — `DERIVED_CONSTRUCTIVE` (with `S(2) -> S(3)` glyph-spelling bridge kept `OPEN`).
- **`Holds On (Terms)`:**
  - **Task:** Separate `(0, 1)` on `R2L` with minimal secondary arity cost among length-2 responses.
  - **Comparison Class:** Valid 2-item sequences `δ = [a, b]` under `validResponse R2L 0 1 δ`.
  - **Cost Measure:** Lexicographic `(mu1 δ, aritySum δ)`.
- **`Lean / Code Receipt`:** [Ch02_FibersAndU1.lean](lean4/GenesisAtlas/Ch02_FibersAndU1.lean) — `deltaU0_valid`, `deltaU1_valid`, `deltaBL_valid`, `deltaBD_valid`, `mu2_unary_unique_R2L`, `U0_U1_datum_swap_iso` (all `[propext, Quot.sound]`), `uniform_rule_erases_separation` (`[propext]`); Python check `test_u1_r2l_minimality_and_mutation_controls` in [test_chunk1_rungs01.py](code/tests/test_chunk1_rungs01.py).
- **`Obstructed Inference / Countermodel`:**
  1. Requiring `aritySum [a, b] ≤ 1` isolates the two responses `deltaU0` and `deltaU1` (`(2, 1)`) uniquely via constructive pattern elimination (`mu2_unary_unique_R2L`), and swapping the data carries each regime’s instances to the other’s (`U0_U1_datum_swap_iso`). `RegimeIso` checks inverse data equations and instance membership in both directions. The swap reverses the ordered requirement `(0,1)`. Relaxing arity sum to `2` admits binary responses `deltaBL` and `deltaBD` at `(2, 2)`.
  2. Appending `newRuleAll 0` after `deltaU0` collapses separation while keeping data/insts intact (`uniform_rule_erases_separation`, `TFQ-0385` / `WDP-P000-017`).
  3. As logged in Table A and Table C of [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md), this `(2, 1)` item minimum does **not** settle `k ≥ 1` fresh glyph types without a separate spelling/reader term (`S(2) -> S(3)` remains `OPEN`).
- **`Provenance & Boundary Link`:** Reconstructs `WDP-P000-008`, `mu2_unique`, `isoU1U0`, and `TFQ-0385` (`UniformRuleErasesSeparation`).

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

## Chapter 3 — `S(n)` Witness Tower, `MSS-N` Grammar & Sharp Capacity

Chapter 3 enforces a three-way boundary between Sense (a) wire section–retraction maps, Sense (b) symmetric actions and alphabet-size separation, and `S(n)` witness-tower glyph accounting, pins mandatory `Table B` refutations (`TFQ-0520`, `MSS-2 ≠ S(2)`, inert `snImport`), and formalizes hardened `LawfulLift`, external `Resolves`, three-way `EvolutionStep`, constructive `fin_pigeonhole`, sharp capacity `HasCapacity`, and exponential `pow2` backlog growth. All `49` public theorems compile in [lean4/GenesisAtlas/Ch03_SnMssnCapacity.lean](lean4/GenesisAtlas/Ch03_SnMssnCapacity.lean) (`0 sorry`, `0 Classical.choice`, `0` custom `axiom` declarations), paired with Python finite controls in [code/controls/chunk2_sn_endogenous_controls.py](code/controls/chunk2_sn_endogenous_controls.py).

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

### 3.4 Hardened `Stage`, `LawfulLift`, Anti-Cheat `zeroCost_surj` & External `Resolves` (`GCA-C3-04`)

- **`Claim ID` & `Status`:** `GCA-C3-04` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Finite-glyph `Stage X`, `LawfulLift S S'` carrying `retract_iff`, `zeroCost_surj`, and `forget_rep`, and external separation predicate `Resolves need S'`.
- **`Lean / Code Receipt`:** [Ch03_SnMssnCapacity.lean](lean4/GenesisAtlas/Ch03_SnMssnCapacity.lean) — `not_eliminable_of_obstruction`, `LawfulLift.sectionLaw`, `LawfulLift.embed_inj`, `LawfulLift.retract_off_image_none`, `LawfulLift.preservesPrior`, `no_zeroCost_lift_unit_to_bool`, `oracle_sum_cheat_blocked_by_zeroCost_surj`, `rule1_elimination_nonvacuous`, `repCompat_blocks_obstruction_resolution`, `resolves_blocks_constant_report_on_bool` (all `[]`).
- **`Obstructed Inference / Countermodel`:** `zeroCost_surj` blocks smuggled `Unit → Bool` or `E → E ⊕ (E × Y)` capacity at zero glyph cost while leaving unused-capacity elimination inhabited (`rule1_elimination_nonvacuous`); forcing `S'.rep x = l.embed (S.rep x)` blocks resolving existing obstructions (`repCompat_blocks_obstruction_resolution`).
- **`Provenance & Boundary Link`:** Reconstructs `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/gemini/jeremys_insanity.lean` §3 (`Prompts 5 & 9`).

### 3.5 Three-Way `EvolutionStep` & Unique Minimal Lift Cost (`GCA-C3-05`)

- **`Claim ID` & `Status`:** `GCA-C3-05` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:**
  - **Task:** Resolve demand `need : X -> Y` from base stage `S`.
  - **Comparison Class:** All lifts `l : LawfulLift S S'` satisfying `C.Admissible S' l` and `Resolves need S'`.
  - **Cost Measure:** `l.addedGlyphs : Nat`.
- **`Lean / Code Receipt`:** [Ch03_SnMssnCapacity.lean](lean4/GenesisAtlas/Ch03_SnMssnCapacity.lean) — `eliminate_not_minimalLift` (`[propext, Quot.sound]`), `stuck_not_resolvable` (`[]`), `minimalLift_rules_out_zero_cost` (`[propext, Quot.sound]`), `minimalLift_cost_unique` (`[propext, Quot.sound]`).
- **`Obstructed Inference / Countermodel`:** The three `EvolutionStep` branches (`eliminate`, `minimalLift`, `stuck`) are mutually incompatible for one `(S, need, C)`, and any two admissible resolving `minimalLift` witnesses under `C` agree on their minimal added glyph cost (`minimalLift_cost_unique`).
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §3 (`Jeremy's Two Laws` + explicit `stuck` boundary).

### 3.6 Sharp Capacity Lower Bound, Cantor Diagonal & `pow2` Backlog Growth (`GCA-C3-06`)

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

## Claim Hygiene Summary

1. **What it supports:** Constructive, `Classical.choice`-free Lean 4 (`v4.33.0` and `v4.35.0`, `-DwarningAsError=true`) verification of all `132` public theorems across [Ch01_GroundAndDiff.lean](lean4/GenesisAtlas/Ch01_GroundAndDiff.lean) (`32`), [Ch02_FibersAndU1.lean](lean4/GenesisAtlas/Ch02_FibersAndU1.lean) (`34`), [Ch03_SnMssnCapacity.lean](lean4/GenesisAtlas/Ch03_SnMssnCapacity.lean) (`49`), and [Ch04_HorizonAndEndogenous.lean](lean4/GenesisAtlas/Ch04_HorizonAndEndogenous.lean) (`17`), together with finite Python controls (`test_chunk1_rungs01.py`: `7` tests; `test_chunk2_sn_endogenous.py`: `4` tests).
2. **What it does not support:** Chapters 5–8 (FOC gluing/monodromy, Signed Bell `W ≤ 2·N`, Authorization Incompleteness, `06_wdp` handoff), discharge of `OWE-05`, `U0` quiet `"I am"`, `S(2)->S(3)` glyph-spelling bridges, `004_genesis_ongoing` 15 partial seeds (`pin e38945d`), or any modification/deletion of baseline legacy files.
3. **Narrowest defensible claim:** On their stated `Terms`, Chapters 1–4 establish `GCA-C1-01..06`, `GCA-C2-01..06`, `GCA-C3-01..06`, and `GCA-C4-01..06` with zero `Classical.choice`, zero `sorry`, and zero custom `axiom`s while keeping every documented refutation and open obligation explicit.
4. **Next test needed:** Execute Chunk 3 (`Ch05_ObstructionAndGluing.lean`, `Ch06_SignedBell.lean`, FOC/Bell controls, and Chapters 5–6 of `paper.md`).
