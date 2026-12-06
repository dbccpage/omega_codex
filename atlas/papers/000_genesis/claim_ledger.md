# Omega Codex Cosmos Atlas — Canonical Claim Ledger

**AuthorityEffect:** None.
**Status:** Chunk 1 Active (`GCA-C1-01..06` and `GCA-C2-01..06` populated; `GCA-C3..C8` remain `PLANNED_CHUNK_2..4`).
**Baseline Revision:** `origin/main` at `10f3346a48` (`10f3346a481c132021f9f1745357cba772fbfb43`); Chunk 0/0.1 merged at `4936560c97`.

---

## 1. Five-Field Canonical Claim Record Schema

Every substantive claim added to `paper.md` across Chunks 1–4 MUST have a matching entry below with all five fields populated:

1. **`Claim ID` & `Status`:** Unique band ID (`GCA-C<chapter>-<index>`) and verified status (`DERIVED_CONSTRUCTIVE`, `DERIVED_WITH_DECLARED_CHOICE`, `FINITE_CONTROL`, `STRUCTURAL_OBSTRUCTION`, `REFUTED`, `OPEN`, or `WITHDRAWN`).
2. **`Holds On (Terms)`:** Explicit caller/party supplies (`Terms`, `holds_on`, `supplies_terms`) required for the statement to count, plus `(task, comparison class, cost measure)` whenever stating a minimum or lower bound.
3. **`Lean / Code Receipt`:** Exact Lean 4 module + theorem symbol (with `#print axioms` dependency tuple under `leanprover/lean4:v4.33.0`) and/or `code/` test symbol.
4. **`Obstructed Inference / Countermodel`:** Concrete witness or countermodel showing which stronger reading fails when a term is dropped.
5. **`Provenance & Boundary Link`:** Upstream DAG node IDs, paper claims, or explicit fences in [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md).

Formal distinction, structural obstruction, operational specification, and performed witnessing remain separated in every row.

---

## 2. Reserved Chapter Claim Bands (Chunks 1–4)

| Chapter & Band | Target Chunk | Status in Chunk 0 | Scope & Mandatory Boundary Cross-Link |
| --- | --- | --- | --- |
| `GCA-C1-*` (Ground, `<>` Grammar, `(X, D, Z)`, `G3`, `S2`/`D2`) | `Chunk 1` | `CHUNK_1_POPULATED` | `GCA-C1-01..06` populated in §3; `U0` quiet `"I am"` prose-only and `OWE-05` open per [refuted_and_open_register.md](docs/refuted_and_open_register.md). |
| `GCA-C2-*` (Pre-Genesis Fibers, Homology, `U1` `(2,1)` Min, `BypassContact`) | `Chunk 1` | `CHUNK_1_POPULATED` | `GCA-C2-01..06` populated in §4 (`0` `Classical.choice`); `(3,2)` exchange kept separate and `S(2)->S(3)` glyph bridge open. |
| `GCA-C3-*` (`S(n)` Sense a/b/Tower, `MSS-N`, `capSum`, `LawfulLift`) | `Chunk 2` | `PLANNED_CHUNK_2` | Must enforce `MSS-2 ≠ S(2)`, Postnikov refutation (`TFQ-0520`), and inert import fences. |
| `GCA-C4-*` (Dynamic Lookahead, Disturbance, Endogenous Self-Improvement, Mirror) | `Chunk 2` | `PLANNED_CHUNK_2` | Must separate internal build/calibration limits from structural limits surviving all internal moves. |
| `GCA-C5-*` (FOC Cochain Exactness, `BundleTerms`, Cyclic Monodromy, Chromaticity) | `Chunk 3` | `PLANNED_CHUNK_3` | Must keep local vs. global gluing, `cover_refinement_preserves_drift`, and disjoint FOC pillars honest. |
| `GCA-C6-*` (Signed Bell, PR Negative Mass `W ≤ 2·N`, Five `14/5` Separation) | `Chunk 3` | `PLANNED_CHUNK_3` | Must distinguish the five `14/5` CHSH objects; no Hilbert/Tsirelson overclaim. |
| `GCA-C7-*` (Auth Incompleteness, `Know / Accomplish / Certify`, `OpenInterface`) | `Chunk 4` | `PLANNED_CHUNK_4` | Must preserve `OWE-4264` and `TFQ-0330` open boundaries alongside finite `agent_exact_boundary` / `OpenInterface`. |
| `GCA-C8-*` (Direct WDP Handoff Interface: `WD2`, `GEN-WDP-73`, `O01..O05`) | `Chunk 4` | `PLANNED_CHUNK_4` | Must preserve `GEN-WDP-O01..O05`, `TFQ-0581` linear `L ≤ N·(2·eps)`, `TFQ-0570` constant-true firewall, and `15` partial seeds open. |

---

## 3. Chapter 1 Populated Claims (`GCA-C1-01..06`)

All Chapter 1 Lean claims reside in [lean4/GenesisAtlas/Ch01_GroundAndDiff.lean](lean4/GenesisAtlas/Ch01_GroundAndDiff.lean) (`32` public theorems: `19` `[none]`, `13` `[propext]`, `0` `[Classical.choice]`, `0` `[sorryAx]`) and Python finite controls in [code/controls/chunk1_rungs01_controls.py](code/controls/chunk1_rungs01_controls.py).

| `Claim ID` & `Status` | `Holds On (Terms)` | `Lean / Code Receipt` | `Obstructed Inference / Countermodel` | `Provenance & Boundary Link` |
| --- | --- | --- | --- | --- |
| `GCA-C1-01` (`DERIVED_CONSTRUCTIVE`; `OWE-05` stays `OPEN`) | Discriminated `HostInput α` with a value only in `declaredCarrier a`. `parseMark` returns a `ParsedToken` | `Ch01`: `missing_ne_emptyWord` (`none`), `literalMark_ne_emptyWord` (`none`), `bare_literal_no_carrier_element` (`none`); [test_chunk1_rungs01.py](code/tests/test_chunk1_rungs01.py) `test_angle_bracket_four_states_separate` | The Python literal-mark result carries zero occurrence positions (`parse_angle_bracket_four_states("<>") = ("literal_mark", ())`) | [paper.md](paper.md) §1.1, `WDP-P000-001`, [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md) `OWE-05` |
| `GCA-C1-02` (`DERIVED_CONSTRUCTIVE`) | `X : Type`, `D : X -> X -> R`, `Z : R -> Prop`, offer predicate `against : X → Prop`, local diagonal zero `Z (D x x)` in `noSameness_ne_local` | `Ch01`: `noSameness_ne_local` (`none`), `singleton_nonzero_self` (`[propext]`), `sameness_does_not_entail_eq` (`none`), `distinct_results_can_count_as_nothing` (`none`), `empty_offer_yields_neither` (`none`), `alternatives_change_verdict` (`[propext]`), `nothingness_pairwise_of_symm_trans` (`none`), `nothingness_iff_no_somethingness_of_stable` (`none`) | No `Sameness -> x = y`; `D false true ≠ D true false` under constant `Z`; empty offer yields neither; the reverse implication uses an inhabited offer and stability on that offer | [paper.md](paper.md) §1.2, `fm/lean/DifferenceVocabulary.lean`, [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md) Table B |
| `GCA-C1-03` (`STRUCTURAL_OBSTRUCTION` / `FINITE_CONTROL`) | `G3` (`ind3`), `nearCm` (`10, 11, 12` cm tol `1`), the two projections on `Bool × Bool`, Q12 update `g = (0, 2, 1)` | `Ch01`: `ind3_refl`, `ind3_symm`, `ind3_not_trans`, `non_transitive_blocks_quotient`, `nearCm_refl`, `nearCm_symm`, `nearCm_not_trans`, `nearCm_blocks_label_quotient`, `horizontal_sameness_independent_of_target`, `fixed_input_zero_can_separate_alternatives` (`[propext]`), `missed_right_switch` (`none`); `test_non_transitive_quotients_blocked_and_mutation_restores`, `test_grok_l6_map_invalidation_exact_six_of_twenty_seven` | `0/27` quotient maps for `G3` and `nearCm`; drop transitivity leaves `Nothingness` with `NoSameness` between `0,1`; `missed_right_switch`; `6/27` bijective survivors on Q12 | [paper.md](paper.md) §1.3, `grok_passes_0-4_results.md` §1 & Q12 (`L6`) |
| `GCA-C1-04` (`DERIVED_CONSTRUCTIVE`) | `Diff R` relation on `X`, pair `w : X × X`, `Irrefl R` only where named | `Ch01`: `irrefl_witness_ne`, `selfdiff_consistent`, `symm_selfdiff_consistent`, `meta_diff_without_assertion`, `factors_through_point_iff`, `no_witness_on_subsingleton` (all `none`) | Self-difference stays consistent absent `Irrefl`; subsingleton has no witness; one map from `Unit` hits both named values iff they coincide | [paper.md](paper.md) §1.4, `003_u1_genesis/lean4/Derivation/PrimDiff.lean` |
| `GCA-C1-05` (`DERIVED_CONSTRUCTIVE`) | Pointed `D2` (the map preserves the two named endpoints) vs. unpointed `S2` (`Bool` apartness); local refusal on `Bool` | `Ch01`: `D2_aut_rigid` (`none`), `S2_aut_swap` (`[propext]`), `D2_unique_morphism` (`none`), `local_refusal_without_global_irrefl` (`none`) | `S2` has swap automorphism while `D2` is rigid (`id` only); local refusal at `(0,1)` does not require global irreflexivity | [paper.md](paper.md) §1.5, `D2_initial_pointed`, `ne_of_local_refusal` |
| `GCA-C1-06` (`FINITE_CONTROL` + `OPEN`) | `000_u0_eschaton/decision_memory/receipt.json` + `reference_review.json`; writes defined as `effect ∈ {"APPLIED", "ACK_MISSING"}` | `check_u0_decision_memory_census` / `test_u0_decision_memory_real_census_and_sensitivity`; `16` total, `13` `Verified`, `4` writes, `9` Verified non-writes, `36` unordered pairs | Reclassifying `ACK_MISSING` drops writes to `3` and pairs to `30`; quiet `"I am"` remains prose-only and `OPEN` | [paper.md](paper.md) §1.6, `grok_passes_0-4_results.md` Pass 1 |

---

## 4. Chapter 2 Populated Claims (`GCA-C2-01..06`)

All Chapter 2 Lean claims reside in [lean4/GenesisAtlas/Ch02_FibersAndU1.lean](lean4/GenesisAtlas/Ch02_FibersAndU1.lean) (`34` public theorems: `17` `[none]`, `9` `[propext]`, `1` `[Quot.sound]`, `7` `[propext, Quot.sound]`, `0` `[Classical.choice]`, `0` `[sorryAx]`) and Python finite controls in [code/controls/chunk1_rungs01_controls.py](code/controls/chunk1_rungs01_controls.py).

| `Claim ID` & `Status` | `Holds On (Terms)` (inc. task / class / cost for bounds) | `Lean / Code Receipt` | `Obstructed Inference / Countermodel` | `Provenance & Boundary Link` |
| --- | --- | --- | --- | --- |
| `GCA-C2-01` (`DERIVED_CONSTRUCTIVE`) | General `report : H -> V`, `answer : H -> S` for collision/uniqueness; finite `Fin n` with `[DecidableEq V]` for constructive factorization | `Ch02`: `factors_implies_fiber_constant` (`none`), `no_decoder_of_collision` (`none`), `history_factor_unique` (`[Quot.sound]`), `factor_not_unique_off_image` (`none`), `findRepPair_complete` (`[propext]`), `evalFromRep_some` (`none`), `finite_fiber_constant_factors` (`[propext]`), `first_lost` (`none`), `doubled_descends` (`none`); `test_finite_fiber_factorization_and_collision` | Legacy `history_report_criterion` used `Classical.choice`; off-image extensions are non-unique; `(true,false)` and `(false,true)` collide in `first_lost` | [paper.md](paper.md) §2.1, `WDP-P000-004..005`, `WDP-P001-018`, Table D |
| `GCA-C2-02` (`DERIVED_CONSTRUCTIVE`) | `ChainComplex1` records, maps commuting with both boundaries and preserving zeros, and a left inverse in degree one | `Ch02`: `retraction_injective_on_cycles` (`none`), `retraction_preserves_nonzero_homology` (`none`), `attachment_kills_cycle_keeping_names` (`none`) | Changing degree two from `Empty` to `Int` with identity `d2` makes the degree-one cycle `1` a boundary | [paper.md](paper.md) §2.2, `E-07`, `WDP-P001-007..013`, `ChainFragment` |
| `GCA-C2-03` (`DERIVED_CONSTRUCTIVE`) | **Task:** separate `(0,1)` on `R2L`. **Class:** declared `Item` lists `validResponse R2L 0 1 δ`. **Cost:** `mu1 δ = δ.length` | `Ch02`: `no_insts_no_separation` (`[propext]`), `applyDelta_single` (`[propext]`), `applyDelta_pair` (`[propext, Quot.sound]`), `cost1_insufficient_R2L` (`[propext]`), `validResponse_R2L` (`[propext]`), `reversed_order_fails` (`[propext]`); `test_u1_r2l_minimality_and_mutation_controls` (`0` length-1 valid) | Length `≤ 1` fails (`0` valid); `newInst` before `newForm` returns `none`; empty `insts` cannot separate | [paper.md](paper.md) §2.3, `E-03`, `WDP-P000-007` |
| `GCA-C2-04` (`DERIVED_CONSTRUCTIVE`; glyph bridge `OPEN`) | **Task:** separate `(0,1)` on `R2L` at length `2` & `aritySum ≤ 1` vs. `2`. **Class:** `validResponse R2L 0 1 [a,b]`. **Cost:** `(mu1, aritySum)` | `Ch02`: `deltaU0_valid`, `deltaU1_valid`, `deltaBL_valid`, `deltaBD_valid`, `mu2_unary_unique_R2L`, `U0_U1_datum_swap_iso` (all `[propext, Quot.sound]`), `uniform_rule_erases_separation` (`[propext]`); `test_u1_r2l_minimality_and_mutation_controls` | The datum swap preserves the instance lists. Only `deltaU0` and `deltaU1` qualify at `(2,1)` (`deltaBL/BD` sit at `(2,2)`); `newRuleAll 0` erases separation (`TFQ-0385`); `S(2)->S(3)` fresh-glyph count stays `OPEN` | [paper.md](paper.md) §2.4, `WDP-P000-008`, `TFQ-0385`, [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md) Table A & C |
| `GCA-C2-05` (`DERIVED_CONSTRUCTIVE`) | **Task:** populate both symmetric orientations `(0,1)` and `(1,0)` in binary form on `R2L`. **Class:** valid item deltas. **Cost:** `(3, 2)` witness | `Ch02`: `exchange_delta_cost_3_2` (`[propext]`); `test_u1_r2l_minimality_and_mutation_controls` | Distinct task from one-pair `mu2_unary_unique_R2L`; no minimality theorem for `(3,2)` exchange is claimed here | [paper.md](paper.md) §2.5, `grok_passes_0-4_results.md` §2 Pass 3 |
| `GCA-C2-06` (`DERIVED_CONSTRUCTIVE`; routing `OPEN`) | `ContactHistory` fields `covered`, `bypassLoaded`, `bypassReported`, `namedPeer`, `currentSample`, `releasedByChoice`, and `selectedPresent` | `Ch02`: `liveWired_answered`, `warrants_answered_iff`, `list_warrants_answered_iff_dec`, `defeat_tapped_motor`, `defeat_public_cue`, `defeat_earlier_replay`, `defeat_disjoint_pair`, `orbit_coverage_does_not_entail_answered` (all `none`); `test_bypass_contact_defeats_and_single_bit_sensitivity` | Any of `tapped`, `cueStroke`, `replay`, `disjoint` preserves `OrbitCovered` while falsifying `warrants_answered`; external routing/peer stays `OPEN` | [paper.md](paper.md) §2.6, `02_whose_answer_reached_me.md` |

---

## 5. Baseline Registry (Preserved Unmodified)

- **Legacy Claims Tracked Without Modification:** Existing [paper/paper_claim_ledger.md](paper/paper_claim_ledger.md) (`E-01..E-08`, `WDP-P000-*`, `WDP-P001-*`, `PGM-*`, `SN-*`), [dag/derivations/01_pregenesis/CLAIM_LEDGER.md](../../../dag/derivations/01_pregenesis/CLAIM_LEDGER.md) (`522` primary claims), [dag/derivations/03_finite_obstruction/CLAIM_LEDGER.md](../../../dag/derivations/03_finite_obstruction/CLAIM_LEDGER.md) (`91` primary claims), and [dag/derivations/06_wdp/README.md](../../../dag/derivations/06_wdp/README.md) (`151` primary claims) remain untouched in Chunk 1.
- **Open Obligations Pinned Before Recomposing:** All withdrawn/killed items, refutations, and `OPEN` obligations stay catalogued in [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md).

---

## 6. Claim Hygiene Summary

1. **What it supports:** Populates all `12` claim records (`GCA-C1-01..06`, `GCA-C2-01..06`) for Chapters 1–2 with grouped receipts covering the `66` compiled, `Classical.choice`-free public theorems in [Ch01_GroundAndDiff.lean](lean4/GenesisAtlas/Ch01_GroundAndDiff.lean) and [Ch02_FibersAndU1.lean](lean4/GenesisAtlas/Ch02_FibersAndU1.lean) (`v4.33.0` and `v4.35.0`) plus the `7` tests in [test_chunk1_rungs01.py](code/tests/test_chunk1_rungs01.py).
2. **What it does not support:** Claims in Chapters 3–8 (`GCA-C3..C8` remain `PLANNED_CHUNK_2..4`), or discharge of any `OPEN` row (`OWE-05`, `U0` quiet `"I am"`, `S(2)->S(3)` glyph bridge, or `BypassContact` routing).
3. **Narrowest defensible claim:** Every Chapter 1–2 claim holds strictly on its stated `Terms` and verified theorem/test witness, with zero hidden `Classical.choice`, zero `sorry`, and zero withdrawn proposals reactivated.
4. **Next test needed:** Populate `GCA-C3-*` and `GCA-C4-*` in Chunk 2 after the Chunk 1 review and merge.
