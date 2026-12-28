# Institutional vs actor perception divergence — Claim Ledger

`AuthorityEffect: None.` Atomized 2026-12-27 from the consolidated paper
(`atlas/999_consolidation/perception_divergence.md` at base
`dcf97bc1703a846237c51de9a7107deaf392af33`). All statuses are
**source-stated**; nothing was recompiled or re-run in the consolidation pass.

| # | Claim (paper location) | Status | Evidence (as stated in source) |
|---|---|---|---|
| D1 | Zero-residual criterion and collision lower bound ⌈max fiber spread/2⌉ for `residual(s) = agg(report(s)) − pooled(s)` (§2) | Source-stated Lean theorems `zero_residual_iff`, `collision_lower_bound` | `Divergence.lean`, Lean 4.35.0, core only, 15 theorems, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound` |
| D2 | Drift monotonicity: `theta_mono`, `kstep_mono`, `kstep_le` (§4) | Source-stated Lean theorems | Same file/audit as D1 |
| D3 | Challenger instance: `challenger_gap` residual = 3; `gap_by_prefix`, `drift`, `no_drift_no_gap` (64 states), `gap_nonneg` (§§3–4) | Source-stated Lean theorems on the stylized model | Same file/audit as D1; model assumptions A0–A8 below |
| D4 | Room dynamics: `local_green`, `global_red`, `room_stalls`, `room_tips`, `falsification_gap` (§4) | Source-stated Lean theorems | Same file/audit as D1 |
| D5 | Rust residual checker: all 6 edges locally green, worst-case residual ≥ 2 orders of magnitude; `Dag::validate`, `evaluate`, `residuals`, `descent` (§§2, 4) | Source-stated Rust tests (12 tests) | `code/divergence` crate, std-only |
| D6 | Assumptions A0–A8 (Feynman Appendix F figures, pooled = max, K = 4, `E(s)=5−s`, log10 residuals, θ update rule, stylized STS flight record, Kuran thresholds `[0,0,3,3,4]`) (§Assumptions) | **Supplied / stylized** — modelling choices stated in the source, not empirical findings | Source §Assumptions |
| D7 | Open obligations: general cascade fixed point, general Lean DAG, A3 calibration, Crawford–Sobel/Garicano parameters, Omega economics crate location (§Open obligations) | **Open** — named unresolved in the source | Source §Open obligations |

Does not establish: that the stylized Challenger model calibrates to the
historical event beyond the stated assumptions, or any claim outside the
finite model. The consolidation adds no evidence.
