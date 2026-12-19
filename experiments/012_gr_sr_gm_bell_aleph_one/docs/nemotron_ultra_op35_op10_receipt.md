# Nemotron Ultra OP-3.5 & OP-06–OP-10 Integration Receipt

**AuthorityEffect:** None.
**Source file:** [nemotron_ultra_output.md](../../fugu/kimi/nemotron_ultra_output.md)
**Model:** `nvidia/nemotron-3-ultra-550b-a55b` (NVIDIA Integrate, free tier)
**Response ID:** `chatcmpl-dc6c9312-bd0c-4f1c-ba09-62044b574a87`
**Finish reason:** `stop` (`SSE done: True`)
**Duration:** `179.1s`
**Input size:** `145,598` chars (`paper.md` full context + OP-3.5–OP-10 prompt)

## Scope Note

This receipt records a single external LLM run whose outputs summarize and propose solutions to `OP-3.5` and `OP-06`–`OP-10`. Passing SSE completion is not mathematical verification. Every claim integrated into [paper_claim_ledger.md](../paper_claim_ledger.md) is checked separately against [paper.md](../paper.md), [paper_claims.rs](../code/tests/paper_claims.rs), and [Paper012Claims.lean](../lean/Paper012Claims.lean).

## Summary of Integrated Outputs

| Target | Key Output | Independent Check / Audit Note |
|---|---|---|
| **OP-3.5** | Bounded compatibility for `J_Q` (block-diagonal direct sum) and `J_NS`; PR box (`S=4`) counterexample; `J_0` (`P_+(0)=1, P_+(1)=1/2`) and `J_delta` (`P_+(2)=1/2` vs predicted `0`) tidal-phase exclusions; unrestricted drift countermodel. | `J_0` and `J_delta` finite algebraic witnesses checked in Rust (`op35_and_op09_tidal_phase_j0_and_j_delta_obstructions`) and Lean (`op35_j0_witness_nonzero`, `op35_j_delta_k2_contradiction`). |
| **OP-06** | Stationary `(R,S,W)` realization conditions, cycle holonomy, bilinear lift `B^(o)`, hidden-null countermodel `CM-P-03`, and relay-dominance violation (`W_13 = 2/3 < 17/24`, residual `-1/24`). | **Audit correction:** The raw Nemotron response wrote the origin-gauge shift as `b_{ij} -> b_{ij} + a_j h_j - a_i h_i`, which does not leave `S_{ij}` invariant when `a_i != a_j`. With normalized shift `u_i = h_i / a_i`, `b_{ij}' = b_{ij} + a_j (u_j - u_i)` and `b_{ji}' = b_{ji} + a_i (u_i - u_j)` preserve `R_{ij}`, `S_{ij}`, and 3-cycle holonomy. Checked in Rust (`op06_origin_gauge_preserves_r_s_and_cycle_holonomy`, `op06_slope_holonomy_and_relay_dominance_obstructions`, `op06_hidden_null_residual_block_determinant`) and Lean (`cycleSum3_gauge_invariant`, `cm_p03_cross_residual_det_neg_one`, `op06_relay_dominance_gap`). |
| **OP-07** | Single bearing record at `t = t_*` (`(0,1,0)` vs `(sin θ, 0, cos θ)`) separates inertial and twirled trajectories sharing identical scalar `(r, tau, F_12, F_21)`. | Corrected acceleration formula `|x''_tw(t_*)|^2 = (v^4/b^2)(cos^2 θ + 1/sin^2 θ) > 0` checked on rational Pythagorean triple `(3/5, 4/5)` in Rust (`op07_twirled_acceleration_nonzero_at_closest_approach`). |
| **OP-08** | Separate certificates for local 2-level geometry (3 MUBs) and bipartite composition (`rho_0 = I/4`, `rho_1 = (I + Y⊗Y)/4`); explicit note that local tomography alone does not force complex QM. | **Audit caveat:** Procedure counts (`6` local, `11` bipartite) are upper bounds from the displayed protocols, not proved lower bounds over all possible POVMs/preparations. Deterministic CHSH bound `|S| <= 2` and `N*(4) = 1/2, N*(12/5) = 1/10` checked in Rust and Lean. |
| **OP-09** | `arccos` 3-point residual and algebraic `Delta_{kk'}` residual; bounded-drift identifiability and unbounded-drift countermodel. | **Audit caveat:** The `arccos` difference formula `R(k1,k2,k3)` is only phase-shift invariant on the principal branch `[0, pi]` with `V = 1`. The algebraic `Delta_{kk'}` test avoids branch ambiguity for `J_0`. |
| **OP-10** | One-loop transport mismatch `K_{ab} = P_b^{-1} P_a` distinguishes metric transport `M` from fixed flat transport `F_0`, but not from adjustable flat transport `F_adj`; no backreaction or quantized geometry identified. | Recorded as conditional/model-level claim in `paper_claim_ledger.md`. Not yet mechanized in Rust or Lean. |

