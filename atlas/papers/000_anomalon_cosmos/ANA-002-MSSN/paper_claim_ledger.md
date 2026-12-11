# ANA-002-MSSN Claim Ledger

- **Level ID:** `ANA-002`
- **Status:** `CONSOLIDATED FROM SOURCE ESTATE` (sourced from `dag/derivations/05_mssn_sn/tfq_0528..0535`, `ANA-002-MSSN/education/`, and `ANA-003-GEN/lean4/GenesisAtlas/Ch03..Ch04`; cross-linked to [`../CLAIM_LEDGER.md`](../CLAIM_LEDGER.md))
- **AuthorityEffect:** None.

`D = 0` stays. `MSS-2` is not `S(2)`. `SameReportTree`, `MSS-8`, and `MSS-18` are `NOT_PORTED`. The cycle theorems in Aleph are a three-edge specialization, not a row license. See [`../canonical_aleph_claim_crosswalk.tsv`](../canonical_aleph_claim_crosswalk.tsv). Reading order is not a proof dependency.

---

## 1. Populated `MSS-N` Claim Bands (`ANA002-*`)

| Band ID | Unified Spine ID | Concept / Source | Verified Lean 4 Owner | Rust / Python Verification Entry Point | Intake Disposition | Notes / Open Boundaries |
| --- | --- | --- | --- | --- | --- | --- |
| `ANA002-GRAM` | `AC-02-01`, `AC-02-02` | `MSS-2 ≠ S(2)` (`SnCarrier` refutation), inert-import firewall (`D = 0`), Ascent Triad (`declared ≠ candidate ≠ licensed`), `Γ38` / `22` public starts in `mssn.ebnf`, syntax ≠ decoding (`TFQ-0528..0533`) | `GenesisAtlas.Ch03.{mss2_ne_s2_base, table_ne_base_stage_zero, no_alphabet_matches_stages_one_two, sn_import_does_not_derive_apart}` | `code/rust/presentation/sameness.rs::{FinPres, decide_same, all_words_agree}`; Python `ANA-002-MSSN/education/code/check_mssn.py` (`39` cases over `22` starts) | `CONSOLIDATED` | Preserves inert-import firewall (`D = 0`); `MSS-1..MSS-6` stay specified targets with unlicensed lift status. |
| `ANA002-CIRC` | `AC-02-03`, `AC-02-04` | Four-gate `obstP` factorization, triangle circulation obstruction `I(d0 g) = 0` vs `I(1,0,0) = 1`, `MSS-8` primal-dual `ℓ¹` cuts (`Φ₁`) and `MSS-18` `ℓ²` Hodge split (`TFQ-0534`, `TFQ-0535`) | `MssnObstructionDetector.{obstP_factors, obst_of_gates, cycle_circulation_coboundary_vanishes, circulation_flux_obstruction, no_scalar_potential_for_unit_flux}` (`education/lean4/MssnObstructionDetector.lean`); `GenesisAtlas.Ch05.{int_cycle3_coboundary_sum_zero, int_cycle3_222_not_coboundary}` | `engine_wdp::cochains::{d0_matrix, d0_adjoint}`; `engine_wdp::fenchel_duality::{WeightedComplex, FenchelDualityReceipt}` | `CONSOLIDATED` | Both `MSS-8` and `MSS-18` stay unlicensed; evaluator labels (`ConcentricDispatcher`, `HodgeProjector`) are uncredited prose tags. |
| `ANA002-HOR` | `AC-02-05` | Finite-horizon tree/Moore stabilization (`SameReportTree ↔ obsTrajectory`), `strict_horizon_separation` on `horizonSys T` | `GenesisAtlas.Ch04.{no_static_next_predictor, sameReportTree_blinds_strategy, sameReportTree_iff_obsTrajectory, strict_horizon_separation}` | `engine_wdp::retention::{tree_behavior_equivalent, compute_exact_behavioral_quotient}` | `CONSOLIDATED` | Bounded finite-depth policy separation; **Task:** separate `(false,0)` vs `(true,0)`, **Class:** `AdaptiveStrategy d`, **Cost:** depth `d`. |
| `ANA002-ENDO` | `AC-02-06`, `AC-02-07` | One-copy complementary disturbance (`disturb_no_xor_recovery`), endogenous self-revision (`targetA` unlocked vs `targetB` blind), mirror handedness (`echoRep` vs `asymRep`) | `GenesisAtlas.Ch04.{no_adaptive_strategy_recovers_both_complementary_bits, disturb_no_xor_recovery, endogenous_self_improvement_unlocks_A, structural_limit_B_survives_all_self_improvement, mirror_pooling_cannot_recover_handedness, mirror_transverse_channel_resolves}` | `MISSING: Python finite controls in ANA-003-GEN/code/tests/test_chunk2_sn_endogenous.py (0/128 at depth 2 with erasure)` | `CONSOLIDATED` | Separates build/calibrate upgrades from invariant obstructions surviving all legal internal moves. |
| `ANA002-BRIDGE` | `AC-01-02`, `AC-02-02` | `TFQ-0514` (`Item`-cost `(2, 1)` to EBNF glyph-count $g(m)$ spelling bridge) & multi-stage assembly | `NONE_BOUND` (`OPEN`) | `MISSING: Requires formal reader + spelling map quantifying over rival encoders` | `OPEN` | Tracks `ANA-001-SN` Questions `Q-03` and `Q-04`; no automatic promotion from `Item` count to fresh glyph types. |

---

## Aleph crosswalk

| Band | Aleph evidence | Remaining boundary |
| --- | --- | --- |
| `ANA002-GRAM` | [Obstruction](../../../../fm/lean/Aleph/0.0.0.0.3.Obstruction.lean) and [Refinement](../../../../fm/lean/Aleph/0.0.0.0.4.Refinement.lean) give conditional report/demand and refinement laws. | No grammar-specific `O` pair or licensed ascent follows without additional data and proof. |
| `ANA002-CIRC` | [CyclePeriod](../../../../fm/lean/Aleph/0.4.0.0.0.CyclePeriod.lean) proves zero period for `d0` and non-exactness of `(1,0,0)` in its `Fin 3 → Int` representation. | The original tuple-based detector remains the owner of its four-gate theorem. No gate-to-decoder equivalence is proved. MSS-8 and MSS-18 remain specified targets here. |
| `ANA002-HOR` | [HorizonCertificates](../../../../fm/lean/Aleph/0.3.6.0.0.HorizonCertificates.lean) constructs `horizonCert` for every `d ≤ T`, blocks a decoder of bounded unit-action trajectories, and imports Ch04's separating strategy at `T + 1`. | This is not a theorem for an arbitrary reply system. |
| `ANA002-ENDO` | [Obstruction](../../../../fm/lean/Aleph/0.0.0.0.3.Obstruction.lean) blocks any decoder once a particular equal-report, unequal-demand pair has been established. | Ch04 supplies the actual disturbance and mirror results; their generic `Cert` instantiation is not claimed here. |
| `ANA002-BRIDGE` | [Refinement](../../../../fm/lean/Aleph/0.0.0.0.4.Refinement.lean) retains supplied data. | It does not prove the `TFQ-0514` item-to-glyph bridge or a minimal cost. |

[RestrictionTransport](../../../../fm/lean/Aleph/0.2.3.3.0.RestrictionTransport.lean) checks preservation on the image of a compatible restriction, and gives a counterexample to lifting every lower obstruction. It does not establish sheaf, higher-cochain, light-cone, or shtuka claims. The original proof owners and receipt pointers above are retained.

---

## 2. Source Crosswalk (`dag/derivations/05_mssn_sn/`)

- `tfq_0528_mssn_atlas_not_derivation.md`: `C(N)` coverage vs. `D(k) = 0` licensed depth (`MSS-2 ≠ S(2)`).
- `tfq_0529_mssn_ascent_triad.md`: Three-way separation `declared successor ≠ candidate lift ≠ licensed lift`.
- `tfq_0530_mssn_alphabet_declarations.md`: `Γ38` / `Σ36` alphabet and 8-dimensional model declaration discipline.
- `tfq_0531_mssn_many_readings.md`: Explicit public-start parsing over `22` starts in `mssn.ebnf` (`39` cases in `check_mssn.py`).
- `tfq_0532_mssn_syntax_not_decoding.md`: Lexical, context-free, and semantic side-condition separation.
- `tfq_0533_mssn_rows_1_to_6_specified.md`: Unlicensed target specifications `MSS-1..MSS-6` (`MSS-5` excluded).
- `tfq_0534_mssn_circulation_obstruction.md`: `MssnObstructionDetector.lean` 4-gate factorization & triangle circulation obstruction.
- `tfq_0535_mssn_l1_cuts_hodge_rows.md`: `MSS-8` (`ℓ¹` primal-dual cochain cut) & `MSS-18` (`ℓ²` Hodge split) target obligations.
