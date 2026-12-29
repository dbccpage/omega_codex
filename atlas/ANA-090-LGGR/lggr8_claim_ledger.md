# Claim Ledger — LGGR Volume VIII (`lggr_viii_online_streaming_discovery_and_runtime_gluing`)

**AuthorityEffect:** `None`  
**Date:** 2026-10-24  
**Lean 4 Toolchain:** `leanprover/lean4:v4.35.0`

| Claim ID | Section | Formal Statement / Summary | Claim Type | Bound Artifact / Proof | Python Binding (`code/tests/test_lggr_viii_core.py`) | Verification Status |
|---|---|---|---|---|---|---|
| `C-01` | §2 | Monotonicity of report-fiber collisions under streaming trace extensions: `HasCollision p q T → (∀ z, z ∈ T → z ∈ T') → HasCollision p q T'`. | `LEAN4_PROOF` | `lean4/LggrVIII.lean` (`LggrVIII.collision_monotonicity`) | `test_online_fiber_collision_detector` | Verified |
| `C-02` | §2 | Deterministic postprocessing preserves streaming report collisions: `HasCollision p q T → HasCollision (f ∘ p) q T`. | `LEAN4_PROOF` | `lean4/LggrVIII.lean` (`LggrVIII.postprocessing_preserves_streaming_collision`) | `test_postprocessing_preserves_streaming_collision` | Verified |
| `C-03` | §2 | Report-only streaming monitor verdict ceiling on colliding fibers: `HasCollision p q T → ∃ x ∈ T, E (p x) ≠ q x`. | `LEAN4_PROOF` | `lean4/LggrVIII.lean` (`LggrVIII.streaming_verdict_ceiling`) | `test_streaming_verdict_ceiling` | Verified |
| `C-04` | §3 | Streaming evaluator defect trichotomy $\Delta_E = E_{g,k} - L_k \in \{-1, 0, 1\}$, with $\Delta_E = -1 \iff (L_k = \mathrm{true} \wedge E_{g,k} = \mathrm{false})$ (NGD: local green, global red). | `LEAN4_PROOF` | `lean4/LggrVIII.lean` (`LggrVIII.streaming_evalDefect_partition`) | `test_streaming_defect_tracking` | Verified |
| `C-05` | §3 | Exact telescoping of signed step differences over arbitrary-length streaming chains: $\sum_{i=1}^n (x_i - x_{i-1}) = x_n - x_0$. | `LEAN4_PROOF` | `lean4/LggrVIII.lean` (`LggrVIII.streaming_chain_telescoping`) | `test_streaming_chain_telescoping` | Verified |
| `C-06` | §3 | Strict separation between online every-prefix admissibility vs endpoint admissibility, separated by excursion trace $[0, 1, 2, 1]$ with budget $B = 1$. | `LEAN4_PROOF` | `lean4/LggrVIII.lean` (`LggrVIII.online_prefix_strictly_stronger_than_endpoint`) | `test_online_prefix_vs_endpoint` | Verified |
| `C-07` | §3 | Monotonicity of prefix budget violation: $\neg \mathrm{PrefixBounded}(B, H) \to \forall H',\ \neg \mathrm{PrefixBounded}(B, H ++ H')$, permitting early rejection of the fixed prefix requirement. | `LEAN4_PROOF` | `lean4/LggrVIII.lean` (`LggrVIII.prefix_violation_monotonicity`) | `test_early_stopping_soundness` | Verified |
| `C-08` | §3 | Streaming unsigned step-magnitude report collision: safe history $[0, 1, 0]$ and excursion history $[0, 1, 2]$ yield identical unsigned reports $[1, 1]$ while diverging on endpoint query. | `LEAN4_PROOF` | `lean4/LggrVIII.lean` (`LggrVIII.streaming_unsigned_report_collision`) | `test_streaming_unsigned_report_collision` | Verified |
| `C-09` | §4 | Two-edge integer chains have zero circulation $D_1 = 0$, exact potential $(0, h_1, h_1 + h_2)$, and zero $\ell^1$ repair cost. | `LEAN4_PROOF` | `lean4/LggrVIII.lean` (`LggrVIII.open_chain_exactness`) | `test_open_chain_exactness` | Verified |
| `C-10` | §4 | Incremental cycle closure obstruction: closing open chain with edge $h_3$ yields circulation $D_1 h = h_1 + h_2 - h_3 \ne 0$ with dual witness $z = (1, 1, -1)$ certifying $\ell^1$ repair distance $\ge 1$. | `LEAN4_PROOF` | `lean4/LggrVIII.lean` (`LggrVIII.incremental_cycle_closure_obstruction`) | `test_incremental_cycle_closure_obstruction` | Verified |
| `C-11` | §5 | Boundary-sufficient gluing certifies composable LGGG: under the assumed product identity and local passes, global integration passes with zero defect ($\Delta_E = 0$). | `LEAN4_PROOF` | `lean4/LggrVIII.lean` (`LggrVIII.boundary_sufficient_gluing_certifies_lggg`) | `test_boundary_sufficient_gluing` | Verified |
| `C-12` | §5 | Boundary insufficiency forces defect: two local passes with divergent global outcomes forces at least one branch to incur $\Delta_E = -1$ (LGGR). | `LEAN4_PROOF` | `lean4/LggrVIII.lean` (`LggrVIII.boundary_insufficiency_forces_defect`) | `test_boundary_insufficiency_forces_defect` | Verified |
| `C-13` | §5 | Empirical measurement of NGD, ZDR, and PGD rates across live OpenRouter agent swarms ($N=8, \mathrm{LPR}=1, \mathrm{GPR}=1, \mathrm{NGD}=0, \mathrm{ZDR}=1, \mathrm{PGD}=0$). | `BENCHMARK_RECEIPT` | `receipts/empirical_ngd_benchmark.json` | `test_empirical_ngd_pgd_rates` | Verified |
| `C-14` | §5 | Tests 1–4 live online discovery receipts and deterministic offline replay verification across multi-agent handoff traces. | `BENCHMARK_RECEIPT` | `receipts/test1_fiber_collision.json`, `receipts/test2_prefix_breach.json`, `receipts/test3_cochain_cycle.json`, `receipts/test4_composable_lggg.json` | `test_online_discovery_replay_tests_1_to_4` | Verified |

## Integration correction (2026-12-15)

C-09/C-10: Lean covers the specified integer chain/triangle, not arbitrary trees; Python covers the simple chain and directed triangle with positive rational weights, and refuses other graphs. C-11 assumes the product identity; the Python helper checks supplied verdicts and a declared boundary flag, not G1–G4. C-12 needs both local passes and divergent global verdicts. C-13 and C-14 are historical receipt replays, not independently authenticated live executions or proof of universal gluing. Test 4 verifies only observed report constancy, not boundary sufficiency or the claimed maximum evaluator defect. The historical `Verified` labels do not constitute a fresh toolchain receipt.

## Lean review of `LggrVIII.lean`

**Statement** Refinement removes all collisions exactly when metadata separates every conflicting pair. Fixed residual cost increases weakly with weights.

**Holds On (Terms)** All input pairs for the refinement claim. Integer weights ordered coordinatewise for the cost claim.

**Discharges / Extends** C11 requires the product identity. Theorems 13–16 cover a specific hole, repair transport, failure of a left inverse and diameter growth. Theorems 17–21 check scalar, Boolean and pairwise properties. Theorems 22–23 preserve coordinate bounds and compare specified costs.

**Counterexamples / Excluded Scope** Two passes allow either global bit. One bit cannot distinguish three answers in one fiber. Raising the first weight from 1 to 4 changes the cheaper of two equal-circulation candidates, so a fixed cost increment can overstate the optimized increment.

**Lean / Rust / Receipt Pointers** Reviewed from `e81919ddcd494bf57ab7d34e2cae2a6489935c3d`. See [the source](lean4/LggrVIII.lean) and [the dependency report](lean4/lean_axioms.txt) for 32 named theorems checked with Lean 4.35.0 and warnings treated as errors. New checks include `local_passes_without_gluing`, `refinement_iff_separates`, `one_bit_insufficient`, `fixed_residual_mono`, `fixed_cost_change_can_overstate`, `triangle_minimum`, `integer_radius_monotone`.
