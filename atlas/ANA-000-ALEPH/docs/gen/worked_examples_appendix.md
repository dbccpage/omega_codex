# Omega Codex Cosmos Atlas — Worked Finite Examples & Reference Tables

**AuthorityEffect:** None.
**Status:** Chunk 6 Appendix (`000_genesis/` Chapters 1–8 deterministic control witnesses).
**Baseline Revision:** `origin/main` at `10f3346a48`; Chunks 2–5 stacked cleanly above `2908430856`.
**Pinned Lean Toolchain:** `leanprover/lean4:v4.33.0` (verified by `verify_lean4_atlas.py` (historical path, retired/not in current tree)).

---

## 1. Purpose & Boundary

This appendix indexes the finite executable witnesses accompanying Chapters 1–8 of [paper.md](../../paper.md) across `code/controls/` (historical path, retired/not in current tree) and `code/tests/`. Each row pairs a finite Python construction (`stdlib` only) with its machine-checked Lean 4 counterpart without extrapolating beyond the stated finite domain or `Terms`.

---

## 2. Chapters 1–8 Worked Control Table

| Chapter | Worked Model & Control Module | Observed Finite Quantities / Outcomes | Paired Lean Module & Key Witness |
| --- | --- | --- | --- |
| **Ch. 1** | `<>` grammar, `G3`, `nearCm`, `Q12`, real `Unpointed` JSON (`chunk1_rungs01_controls.py` (historical path, retired/not in current tree)) | `parse_angle_bracket_four_states("<>") = ("literal_mark", ())`; `0/27` quotient maps on `G3` (`3` pts) & `nearCm` (`10, 11, 12`); `6/27` bijective maps on Q12 `g = (0, 2, 1)`; `Unpointed` census: `16` total, `13` `Verified`, `4` writes, `9` Verified non-writes, `36` pairs | `Ch01_GroundAndDiff.lean` (historical path, retired/not in current tree): `bare_literal_no_carrier_element`, `non_transitive_blocks_quotient`, `missed_right_switch`, `D2_aut_rigid`, `S2_aut_swap` |
| **Ch. 2** | `Fin n` fiber descent, `R2L`, `BypassContact` (`chunk1_rungs01_controls.py` (historical path, retired/not in current tree)) | `first_lost` collapses `(true, false)` / `(false, true)`; `0` valid length-1 `R2L` deltas; `deltaMarkedAlpha`/`deltaMarkedOmega` at cost `(2, 1)` vs `deltaBL`/`deltaBD` at `(2, 2)`; `newRuleAll 0` erases separation; `4` `BypassContact` defeats | `Ch02_FibersAndU1.lean` (historical path, retired/not in current tree): `finite_fiber_constant_factors`, `cost1_insufficient_R2L`, `mu2_unary_unique_R2L`, `exchange_delta_cost_3_2`, `orbit_coverage_does_not_entail_answered` |
| **Ch. 3** | Sense (a)/(b)/tower split, `SnCarrier`, `capSum` (`chunk2_sn_endogenous_controls.py` (historical path, retired/not in current tree)) | `4` free off-image bits on `(1 -> 3)` over `Bool`; `0/200` `carrierCard` vs `1 + g + 3*g^2` matches at stages `0` and `2`; `2^n - n ≥ 1` debt table; finite pigeonhole blocking `Fin (n+1) -> Fin n` | `Ch03_SnMssnCapacity.lean` (historical path, retired/not in current tree): `answer_transport_free_bits`, `postnikov_preserves_pi0_refutes_sn_tower`, `mss2_ne_s2_base`, `no_zeroCost_lift_unit_to_bool`, `minimalLift_cost_unique`, `frugal_delta` |
| **Ch. 4** | `horizonSys T`, `disturbSys`, `ambientSys`, `MirrorState` (`chunk2_sn_endogenous_controls.py` (historical path, retired/not in current tree)) | Strict horizon separation across `T = 0..4`; `0/128` depth-2 `disturbSys` XOR solvers under erasure; `ambientSys` unlocks `targetA` while `targetB` stays collapsed; `echoRep` pools handedness while transverse channel resolves | `Ch04_HorizonAndEndogenous.lean` (historical path, retired/not in current tree): `strict_horizon_separation`, `disturb_no_xor_recovery`, `endogenous_self_improvement_unlocks_A`, `structural_limit_B_survives_all_self_improvement`, `mirror_transverse_channel_resolves` |
| **Ch. 5** | `BundleTerms` gluing, `ViewConflict`, `C3` $\ell^1$ cochains (`chunk3_foc_bell_controls.py` (historical path, retired/not in current tree)) | `0` twisted vs `2` flat sections; `0/8` 2-tag sender-view colorings on triangle conflict (`3` tags pass); open-path residual `0` vs `C3` minimum `ℓ¹ = 6` on `(2, 2, 2)` | `Ch05_ObstructionAndGluing.lean` (historical path, retired/not in current tree): `faithful_iff_noDrift`, `cover_refinement_preserves_drift`, `sender_view_k2_needs_three_tags`, `twisted_no_faithful_carrier`, `int_cycle3_222_not_coboundary` |
| **Ch. 6** | Signed PR table `codexSignedPR`, five `14/5` CHSH objects (`chunk3_foc_bell_controls.py` (historical path, retired/not in current tree)) | `codexSignedPR`: `8` `+3` rows, `8` `-1` rows, `W = 16`, `N = 8`, `2·N = W`; `4` distinct exact `Fraction(14, 5)` tuples (`q2`, `iso`, `sec1911`, `wigner`) plus cleared `14*14 < 8*25` and `16` positive Q2 cells | `Ch06_SignedBell.lean` (historical path, retired/not in current tree): `pr_box_signed_negative_mass_lower_bound`, `pr_box_signed_negative_mass_tight`, `chsh_14_5_gt_classical`, `chsh_14_5_lt_tsirelson_sq`, `five_14_5_tuples_pairwise_distinct` |
| **Ch. 7** | `agentArena` grid, `inspectBounded`, `Triad` (`chunk4_auth_wdp_controls.py` (historical path, retired/not in current tree)) | Unique `16`-cell grid winner `(3, True, 2, 1)`; `0` replay winners under constant `False`/`True`; `inspectBounded(3)` fooled by hidden address `3` until `D = 4`; `0` coupled vs `{False: [False], True: [True]}` inert solutions | `Ch07_AuthTriadOpenTerms.lean` (historical path, retired/not in current tree): `split_fiber_blocks_total_authorization`, `agent_exact_boundary`, `agent_replay_no_grant`, `witness_exhaustion_by_D_iff`, `know_without_certify_gap`, `action_coupled_self_certification_blocked` |
| **Ch. 8** | `GEN-WDP-73`, `TFQ-0581`, `TFQ-0555`, Frontier (`chunk4_auth_wdp_controls.py` (historical path, retired/not in current tree)) | `1 + 15 + 495 + 4*C(22,4) = 29,771`; `classifyThickenedAffine(0, 10, 2, y)` gives `decide0`, `abstainNoRule`, `decide1` and `abstainNoRule` on `(0, 3, 2, 2)`; `TFQ-0555` loop excess `0` vs `1` broken loop; `13` typed open frontier items | `Ch08_WdpInterface.lean` (historical path, retired/not in current tree): `related_trans`, `four_step_authority_refusal_chain`, `gen_wdp_73_arena_count`, `thickened_affine_dyadic_covering_bound`, `carrier_identification_breaks_same23_loop`, `all_frontier_items_remain_open` |

---

## 3. Claim Hygiene Summary

1. **What it supports:** Exact side-by-side lookup of every deterministic finite control witness (`code/controls/chunk1..chunk4` (historical path, retired/not in current tree)) against its paired Lean 4 module (`Ch01`–`Ch08`) and unit test (`16` chunk tests + `2` binding tests).
2. **What it does not support:** Extrapolation beyond finite model sizes, Hilbert/Tsirelson attainment in Ch. 6, CH11 Lean credit for `(0, 6, 4)`, or resolution of any of the `13` typed `.openObligation` items.
3. **Narrowest defensible claim:** Each row reports observed outputs from executable `stdlib` Python controls and `Init`-only Lean 4 theorems checked under `leanprover/lean4:v4.33.0`.
4. **Next test needed:** Execute the final verification suite (`verify_lean4_atlas.py --also-v435`, `verify_atlas_bindings.py`, `unittest`, and `verify_chunk0_custody.py --check-callers`) after Chunk 6 documentation updates.

