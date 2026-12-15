# Sustained Witnessed Difference & Presentation-Independent Action-Phase Research Program

**Jeremy H. Carroll** · Experimental research program specification on declared terms  
**AuthorityEffect:** None. Executable Lean `4.33.0` theorems ([`EnactedProcessCalculus.lean`](../lean4/EnactedProcessCalculus.lean), `43` theorems; `308` total across `13` modules) and zero-float Python checks ([`sustained_difference_calculus.py`](../code/python/sustained_difference_calculus.py), `7` gen / `9` replay tests; `20` suites) verify finite statements on declared `Terms`; zero live trials are reported.

> **Central Program Question:** *Can a finite calculus of locally enacted differences generate phase-sensitive continuation, relativistic transport, and sustained participation through one compatible dynamical construction—and identify the exact terms under which an experiencing individual emerges within it?*

---

## Part I — Eight Foundational Implications and Boundaries

Consolidating [`sources/qm_path_integral_projection/`](../sources/qm_path_integral_projection/paper.md) unifies projection obstructions across QM, GR, reflective revision, and lived appearance into one finite operational grammar on declared `Terms`:

1. **Containerless presentation independence:** Causal linearizations ([`disjoint_swap_preserves_incidence_and_channel`](../lean4/EnactedProcessCalculus.lean)) and joint `S_3 × S_3` frame-quantum gauges ([`enacted_interferometer_full_compatibility_and_gauge_invariance`](../lean4/EnactedProcessCalculus.lean)) treat global charts as bookkeeping without denying local relations.
2. **Intrinsic transitions vs. external $t$:** Backward expansion ($W_0 \subseteq \dots \subseteq W_r = W_\infty$) and proper-time phase accumulate via internal transitions; $t$ enters only via commuting clocks (`ClockComparison`, `EncounterClocks`).
3. **Dual Recovery + Invariance:** Recovery finds minimal sufficient $W_\infty$ or covariant $D = p_2 U_{21}(I - i_1 p_1) U_{10} i_0$; Invariance tests invertible re-presentations $(g_v, u_v)$ (`ReportDescent`, `ResidueRefinement`).
4. **Measurement projection vs. collapse:** Marginal projection $(\rho_Q, \rho_W)$ induces non-semigroup defects ($\Pi(\rho) \ne \rho$) even under reversible unitaries (`phase_echo_actual_vs_projected_gap`).
5. **Enacted participation & adverbial modes:** Active repair (`active_syndrome_repair_sustains_capacity_vs_passive_trace`), fresh stamping (`report_copy_vs_fresh_use_occurrence`), and adverbial access modes (`scalar_summary_collides_adverbial_modes`: perceiving, recalling, reading) require active couplings rather than static strings (`AB-SD-07`).
6. **LGGR separation:** Keep local parity, global reconstructability ($\ker q \subseteq \ker O$, $D = 0$), invertible gauge covariance ($D' = H_2 D H_0^{-1}$, invariant rank), and reconstruction sections ($i_1 \mapsto \tilde{i}_1$, shifting rank `1` vs `0` in `defect_depends_on_reconstruction_section`) separate.
7. **Stratified Tiers (`0 CANDIDATE` rows in [`paper_claim_ledger.md`](../paper_claim_ledger.md)):**

| Affirmative Tier | Ledger Statuses | Exact Scope Covered on Declared Terms | Explicitly Excluded |
| --- | --- | --- | --- |
| **Weak** | `REUSED`, `EXACT_PY_CHECKED` | QM stabilizer/Bell, clock-ratio, and report-descent checks on supplied `Terms` | Deriving Hilbert spaces, Lorentzian intervals, or acquaintance (`FiniteCorrespondenceGate`) |
| **Intermediate (Primary)** | `LEAN4_CHECKED`, `EXACT_PY_CHECKED` | `CNOT`/phase echo, permanent selective $W_\infty$, $D' = H_2 D H_0^{-1}$, 12-dim `S_3` interferometer (`SD-05A/B`, `SD-08B`), static-hold clock collisions, continuity (`SD-07`), `EnactedCarrierPi` & conditional Fork A/B/C verdict (`UM-06A`, `UM-06`, `CH-12`, `UM-09`) | Continuum 3+1D QFT/GR (`SD-08C`), geometry-derived two-arm transport (`SD-08D`), bare scales (`OWE-10704`), or constitutive dark-copy exclusion (`SD-08A`, `CH-11`, `UM-07`) |
| **Strong (Frontier)** | `BENCHMARK`, `OPEN_BRIDGE`, `EMPIRICAL_HYPOTHESIS` | Coupled toy action ($S_{\mathrm{total}}$, $\alpha > 0$), prospective human/hardware trials (`CH-01`, `GR-08`, `QP-03`, `SD-04B`), open bridges (`CH-11`, `UM-07`, `SD-08A/C/D`) | Continuum limits (`OWE-10706`), performed live trials, or solving Chalmers's zombie problem from public data alone |

8. **Four-element synthesis:** **Phase** ($\mathbb{Z}[i] / \mathbb{Q}(\sqrt{2}, i)$) keeps path sensitivity; **Obstruction** ($W_k$, $D$, $H^1$) locates lost sufficiency; **Active Continuation** repairs/stamps fresh loci; **Invariance** ($\mathcal{R}$, swaps) removes chart artifacts under `N2`.

---

## Part II — Reused Mainline Spine and Merged Action-Phase Witnesses (`PI-01`..`PI-06`)

### 2.1 Promoted Mainline Spine (`REUSED` by Reference)

- [`ReportDescent.lean`](../../../lean4/Reasoning/ReportDescent.lean) (`DER-13002`), [`ResidueRefinement.lean`](../../../lean4/WitnessedDifference/ResidueRefinement.lean) (`DER-15020..15022`), [`EngineObstructionGate.lean`](../../../lean4/WitnessedDifference/EngineObstructionGate.lean) (`DER-15050`): fiber constancy and coarsest refinement.
- [`ShadowPhaseBlindDescent.lean`](../../../lean4/WitnessedDifference/ShadowPhaseBlindDescent.lean), [`FiniteProcessComposition.lean`](../../../lean4/WitnessedDifference/FiniteProcessComposition.lean), [`InstrumentAdapter.lean`](../../../lean4/WitnessedDifference/InstrumentAdapter.lean), [`PathAction.lean`](../../../lean4/WitnessedDifference/PathAction.lean): population shadows, Kraus adapters, and path actions.
- [`WalkTransportCovariance.lean`](../../../lean4/WitnessedDifference/WalkTransportCovariance.lean), [`WitnessedIdentityGroupoid.lean`](../../../lean4/WitnessedDifference/WitnessedIdentityGroupoid.lean) (`DER-14300`): walk regauging and 2-groupoids.
- [`ConeIntervalCalibration.lean`](../../../lean4/WitnessedDifference/ConeIntervalCalibration.lean) (`DER-14700`), [`FiniteGravityObstructions.lean`](../../../lean4/WitnessedDifference/FiniteGravityObstructions.lean) (`OWE-10700/10704/10705/10708`): null cones (`dilate 2`, $t^4 - x^4$), bare-scale invariance, and zero stiffness.
- [`FiniteCorrespondenceGate.lean`](../../../lean4/WitnessedDifference/FiniteCorrespondenceGate.lean) (`DER-15009`), [`EncounterClocks.lean`](../../../lean4/Reasoning/EncounterClocks.lean) (`DER-16570`), [`EncounterTestimony.lean`](../../../lean4/Reasoning/EncounterTestimony.lean) (`DER-16571`), [`ActionSufficiency.lean`](../../../lean4/WitnessedDifference/ActionSufficiency.lean): `N2`, legwise clocks, sealed testimony, and action sufficiency.

### 2.2 Merged Five-Qubit Reconciliation, `C_5` Bell Control & Link Adapter (`PI-01`..`PI-06`)

All seven files of [`../sources/qm_path_integral_projection/`](../sources/qm_path_integral_projection/paper.md) stay byte-identical to `cb6c5f298`; [`EnactedProcessCalculus.lean`](../lean4/EnactedProcessCalculus.lean) and [`sustained_difference_calculus.py`](../code/python/sustained_difference_calculus.py) reconcile conventions against [`verify_paper.py`](../code/python/verify_paper.py) (`CH-05`):

| Quantity on $C_5$ Five-Cycle | `chalmers` Ising (`CH-05`) | Merged Graph Circuit ([`FiniteProjection.lean`](../sources/qm_path_integral_projection/lean4/FiniteProjection.lean)) | Exact Verified Reconciliation |
| --- | --- | --- | --- |
| **State & $K_j = Z_{j-1}X_jZ_{j+1}$** | $e^{-i(\pi/4)\sum Z_j Z_{j+1}}|+\rangle^{\otimes 5}$ (`-1`) | $\prod\mathrm{CZ}_{uv} H^{\otimes 5}|0\rangle^{\otimes 5}$ (`+1`) | $\bigotimes_{j=0}^4 Z_j$ multiplies word $x$ by $(-1)^{\mathrm{popcount}(x)}$, flipping $\langle K_j \rangle = +1 \leftrightarrow -1$ across `32` amplitudes (`(-1)^{changes/2}`) with all `180` $q_{\le 2}$ entries equal to $I_2/2, I_4/4$ (`PI-02A/B`). |
| **Lower-bound triple** | *Task:* match `15` `{X_j, Z_j, K_j}` expectations; *class:* factorized `5`-spin product states; *cost:* $d \ge r \approx 0.682328$ ($r^3+r=1$) | *Task:* predict $F_j(\sigma) = \operatorname{Tr}(K_j\sigma)$ on $\{\rho_{C_5}, I_{32}/32\}$ from $q_{\le 2}$; *class:* functions $f(q_{\le 2})$; *cost:* worst-case error $\ge 1/2$ ($\ge 1$ on Bell $\Phi_\pm$) | Distinct triples in [`paper_claim_ledger.md`](../paper_claim_ledger.md) (`PI-03A/B`). |
| **$C_5$ Bell control (`PI-02C`)** | — | *Task:* max $B = \sum \langle K_j \rangle - \langle X^{\otimes 5} \rangle$ (`5` sites, zero postselection); *class:* `1,024` local `X/Z` assignments & mixtures; *score:* `B` | `B <= 4` classically vs `B_Q = 6` (`v > 2/3` under white noise; [`c5_bell_local_ceiling_four_vs_quantum_six`](../lean4/EnactedProcessCalculus.lean); `4` contexts: `3` for `{K_j}` + `1` `X^{\otimes 5}`). |

| Archived Link in `sources/qm_path_integral_projection/paper.md` | Live Target From `docs/` | Live Target From `experiments/ana_000_to_chalmers/` |
| --- | --- | --- |
| Line 46: `../../atlas/archive/080_projection_obstruction/010_projection_obstruction/projection_obstruction.md` | [`projection_obstruction.md`](../../../atlas/archive/003_projection_obstruction/010_projection_obstruction/projection_obstruction.md) | `../../atlas/archive/003_projection_obstruction/010_projection_obstruction/projection_obstruction.md` |
| Line 62: `../../experiments/ana_000_to_chalmers/paper.md` | [`paper.md`](../paper.md) | `paper.md` |

---

## Part III — Six Technical Advances and Targets A & B (`SD-01`..`SD-08A/B/C/D`)

Checked in [`EnactedProcessCalculus.lean`](../lean4/EnactedProcessCalculus.lean) (`43` theorems) and [`sustained_difference_calculus.py`](../code/python/sustained_difference_calculus.py) (with `test_semantic_mutants_rejected`); closed-interferometer `SD-08B` (`LEAN4_CHECKED`) sits in [`../lean4/ClosedInterferometerRegge.lean`](../lean4/ClosedInterferometerRegge.lean), while `SD-08A/C/D` stay `OPEN_BRIDGE`.

### Advance 1 — Endpoint Collision vs. Enacted Intermediate Occurrence (`SD-01`)
[`cnot_echo_endpoint_identity_and_intermediate_collision`](../lean4/EnactedProcessCalculus.lean) verifies `CNOT_{Q->W}^2 = I_4` on all `GMat4` (`16` Paulis in Python), colliding `[I, I]` and `[CNOT, CNOT]` on endpoint channels while separating $\langle Z_Q Z_W \rangle_{t=1}$ (`0` vs `+1`). [`disjoint_swap_preserves_incidence_and_channel`](../lean4/EnactedProcessCalculus.lean) (`6` linearizations of `(X_Q, Z_1, H_2)`) preserves site incidence (`[CNOT, CNOT] -> []` drops `2 -> 0`), and [`walsh_summand_cancellation_not_enacted_occurrence`](../lean4/EnactedProcessCalculus.lean) separates `+1 + (-1) = 0` from enacted occurrence (`AB-SD-01`).

### Advance 2 — Phase-Echo Gap, `(Q, W, F)` Carrier & Static-Hold Clock Collision (`SD-02A`, `SD-02B`)
- [`phase_echo_actual_vs_projected_gap`](../lean4/EnactedProcessCalculus.lean): `[CNOT, S_W, CNOT]` on $|+\rangle_Q|0\rangle_W|0\rangle_F$ gives $\langle Y_Q \rangle_{\mathrm{actual}} = +1$ vs `0` projected and `0` classical mixture $\frac{1}{2}(|00\rangle\langle 00| + |11\rangle\langle 11|)$.
- [`branch_flag_preserves_visibility_vs_which_way_erasure`](../lean4/EnactedProcessCalculus.lean): Branch-independent `F: 0 -> 1` records `Z_F = -1` at `V^2 = 1` (`AB-SD-03`), vs orthogonal `W` (`V^2 = 0`, `(X_Q, X_W) = +1`).
- [`clock_record_visibility_exact_angles`](../lean4/EnactedProcessCalculus.lean) & [`rindler_vs_schwarzschild_static_hold_clock_collision`](../lean4/EnactedProcessCalculus.lean): Lean checks `clockVisibilityNum4` = `(4, 2, 0, 2)` at the `4` Gaussian-integer phases `{1, -i, -1, i}` (`SD-02A`), while the exact `8x8` `QSqrt2I` Python replay ([`sustained_difference_calculus.py`](../code/python/sustained_difference_calculus.py), `SD-02B`) checks $V^2 = \cos^2(\omega\Delta\tau/2)$ across all `6` exact angles `{0, pi/4, pi/3, pi/2, 2pi/3, pi}` (`mu_8` `QSqrt2I` kets vs `{pi/3, 2pi/3}`); both collide **Schwarzschild** ($r_s=1, r_1=4/3, r_2=16/7, \Delta t=1$: $N_1=1/2, N_2=3/4, a_2/a_1=49/216, K_1=2187/1024$) and **Rindler** ($g_0=1, \xi_1=1/2, \xi_2=3/4$: $N_1=1/2, N_2=3/4, a_2/a_1=2/3, K=0$) at $\Delta\tau = 1/4, V^2 = 1/2$ (travel/recombination geometry-to-transport stays `SD-08D` `OPEN_BRIDGE`; assigned-connection 4-leg separation is `SD-08B` `LEAN4_CHECKED`).

### Advance 3 + Targets A & B — Selective Backward Closure, Defect & Active Repair (`SD-03A`..`SD-04B`)
- **Target A ([`backward_closure_stabilizes_le_codim`](../lean4/EnactedProcessCalculus.lean), [`backward_closure_plateau_permanent_and_minimal`](../lean4/EnactedProcessCalculus.lean), [`adaptive_tree_leaf_prob_agrees_on_invariant_closure`](../lean4/EnactedProcessCalculus.lean), [`two_qubit_cnot_pullback_exits_local_subspace`](../lean4/EnactedProcessCalculus.lean), [`two_qubit_selective_measurement_separates_unitary_only_blind_pair`](../lean4/EnactedProcessCalculus.lean)):** *Task:* compute minimal invariant Heisenberg subspace $W_\infty \supseteq W_0$ under dual instrument maps $\{\Phi_{a,o}^*\}$; *Class:* ascending chains ($\dim F(W)=\dim W \implies F(W)=W$) in dimension $D$; *Cost:* expansion steps $r \le D - \dim W_0$ (work counts in Part III-B). Unitary `{H_Q, CNOT}` halts at `[2,3,4,5]` (blind to $\rho_\pm = I_4/4 \pm (I\otimes X)/8$, separated to `(3/8,1/8,1/8,3/8)` vs `(1/8,3/8,3/8,1/8)` by selective `Z_Q` + `H_Q CNOT H_Q`), selective `{H_Q, CNOT, P_0^Q, P_1^Q}` closes at `[2,3,4,5,6]` (matching branching adaptive trees across `I\otimes Z`), and local Cliffords + `CNOT` saturate `[2,3,5,9,13,15,16]`.
- **Target B ([`linear_continuation_defect_factorization_and_covariance`](../lean4/EnactedProcessCalculus.lean), [`defect_depends_on_reconstruction_section`](../lean4/EnactedProcessCalculus.lean)):** $D = p_2 U_{21}(I - i_1 p_1) U_{10} i_0$ transforms as $H_2 D H_0^{-1}$ under invertible gauges (invariant rank) while sections $i_1$ shift rank (`1` vs `0`).
- **Nonlinear `Pi` & Active Maintenance ([`marginal_product_nonlinear_yet_locally_covariant`](../lean4/EnactedProcessCalculus.lean), [`active_syndrome_repair_sustains_capacity_vs_passive_trace`](../lean4/EnactedProcessCalculus.lean)):** $\Pi(\rho) = \rho_Q \otimes \rho_W$ commutes with local unitaries on `|00><00|` (`H_Q ⊗ I_W`, rejecting `badPiDephase`, `AB-SD-04`). Active 2-probe repair scores `1` vs `1/2` passive under correlated drift, `1/2` under independent drift, and $1 - 2p(1-p)$ (`41/50` at $p=1/10$) under readout noise.

### Advance 4 — Unified 12-Dim `EnactedInterferometerProcess` (`S_3`) & 5-Way Transport (`SD-05A`, `SD-05B`)
[`s3_group_laws`](../lean4/EnactedProcessCalculus.lean), [`repS3_orthogonal`](../lean4/EnactedProcessCalculus.lean), [`signS3_nontrivial_hom_and_commutator_loss`](../lean4/EnactedProcessCalculus.lean) establish orthogonal $\mathcal{R}(g)$ and commutator annihilation `[s_{01}, s_{12}] = c_{021}`. [`enacted_interferometer_full_compatibility_and_gauge_invariance`](../lean4/EnactedProcessCalculus.lean) & [`enacted_interferometer_commutator_vs_shadow_and_mutant_rejection`](../lean4/EnactedProcessCalculus.lean) verify 12-dim `(Q_path, Qutrit_S3, F)` forward = backward readout, swap invariance, `S_3 × S_3` regauging (`36/36`), actual `p_+ = 1/2` (`Z_F = -1`) vs shadow `p_+ = 1`, and mutant rejection (`AB-SD-05`). [`five_way_transport_diagnostic_separation`](../lean4/EnactedProcessCalculus.lean) runs `diagnoseWitness` across `(openOffset, closedClockDiff, properAccelNonzero, contractiblePlaquetteNonId, globalLoopNonId)`: `synchronization_coboundary` `(T,F,F,F,F)`, `flat_twin_turnaround` `(F,T,T,F,F)`, `rindler_static_hold` `(T,T,T,F,F)`, `flat_noncontractible_holonomy` `(F,T,F,F,T)`, `local_plaquette_curvature` `(F,T,F,T,T)` + `ConeIntervalCalibration` (`dilate 2`, $t^4 - x^4$).

### Advance 5 — Coupled Toy Action Stiffness & Mass Ratio (`SD-06A`, `SD-06B`)
[`coupled_stiffness_action_vs_zero_stiffness_degeneracy`](../lean4/EnactedProcessCalculus.lean) on $S_{\mathrm{total}}(\kappa) = \frac{\alpha}{2}(\kappa - \kappa_0)^2 + g\,\kappa\,\tau + S_{\mathrm{matter}}$ shows $\alpha > 0$ enforces integer uniqueness with divisibility obstruction (`8k + 4 != 0`), rational $\kappa^* = \kappa_0 - (g/\alpha)\tau$ with equal mass-normalized shifts `1/2 == 1/2` ($m_a = 3, m_b = 6$ vs `1/2 != 1/200` at $m_b = 600$, `SD-06B`), and `OWE-10705` at $\alpha = 0$ without deriving Einstein curvature or `OWE-10704` (`AB-SD-06`).

### Advance 6 — Participant Continuity Algebra & Adverbial Mode Separation (`SD-07`, `SD-08`)

*(Ledger split in [`../paper_claim_ledger.md`](../paper_claim_ledger.md): `SD-08A/C/D` [`OPEN_BRIDGE`], `SD-08B` [`LEAN4_CHECKED`, [`../lean4/ClosedInterferometerRegge.lean`](../lean4/ClosedInterferometerRegge.lean)].)*

- [`branching_fission_not_equivalence`](../lean4/EnactedProcessCalculus.lean): Fission `{(O, L), (O, R)}` is **vacuously transitive** and **asymmetric**; every symmetric transitive extension forces $E(L, R)$ (`512` relations).
- [`merge_origin_recovery_iff_retained`](../lean4/EnactedProcessCalculus.lean): Recovery holds iff $\ker(\mathrm{merge}) \subseteq \ker(\mathrm{origin})$ (`4/16`).
- [`report_copy_vs_fresh_use_occurrence`](../lean4/EnactedProcessCalculus.lean): `0/32` (`0/16` fixed-$s_0$) 2-state token machines separate `[o_0, o_0]` vs `[o_0, o_1]` on `[a, a]`; locus-write mutation separates `(1, 2)` (cost in Part III-B).
- [`freeze_thaw_vs_transcript_reload_separation`](../lean4/EnactedProcessCalculus.lean) & [`scalar_summary_collides_adverbial_modes`](../lean4/EnactedProcessCalculus.lean): Suspension diverges from reload; binary summaries collide `(livePerceive, internalRecall, captionRead)` on `"haloed"`, while `Prop. 2` / `SD-08A` stay `OPEN_BRIDGE` (paired with [`qualia_three_way_verdict.md`](qualia_three_way_verdict.md)).

---

## Part III-B — Resource & Complexity Cost Ledger

| Component / Bound | Exact Counted Work or Resource Cost | Scaling / Operational Requirement |
| --- | --- | --- |
| **Target A (`SD-03A/B`, $N = 16$)** | Z-dephasing `[2]`: `2` apps (`512` mults); unitary `[2,3,4,5]`: `28` (`7,168`); selective `[2,3,4,5,6]`: `80` (`20,480`); Clifford+`CNOT` `[2,3,5,9,13,15,16]`: `315` (`80,640`) | $r \le N - \dim W_0$; $O(m N^4)$ dense ($O(m N^3)$ incremental). |
| **$C_5$ Bell (`PI-02C`)** | `5` qubits, `15` $q_{\le 2}$ (`180` entries), `1,024` vertices, **`4` local contexts** (`3` for `{K_j}` + `1` `X^{\otimes 5}`) | Spacelike isolation, zero postselection, $v > 2/3$. |
| **12-dim Interferometer (`SD-05A/B`, `SD-08B`)** | `12 = 2×3×2` `(Q_path, Qutrit_S3, F)`, `6` `S_3`, `36` `S_3×S_3` (`1,296` `S_3^4`) regaugings, `2` linearizations | Coherent $\mathcal{R}(T_\gamma)$ + branch-independent $X_F$ (`SD-08D` open). |
| **Active 2-probe (`SD-04A`)** | `2` probes/bit (`2×` overhead) | Correlated drift (independent = `1/2`); $1 - 2p(1-p)$ (`41/50` at $p=1/10$). |
| **Freshness (`SD-07`, `UM-08`)** | *Task:* `(1, 2)` on `([o_0,o_0], [o_0,o_1])`; *class:* 2-state token vs locus-write/gap/side-bit; *cost:* `0/32` (`0/16` fixed-$s_0$) token; **`1` locus-ID + `1` stamp bit/locus** (`O(\log L)+L`) | `DER-209`: `1` external side bit on second read; `onsetEdgeStep`: `1` `held` bit + `none` gap. |
| **Toy action (`SD-06A/B`) & clocks (`SD-02A`)** | Exact `Fraction`/`Int` (`O(1)`); Rindler vs Schwarzschild needs $a_2/a_1$ (`2/3` vs `49/216`) or $K$ (`0` vs `2187/1024`) | Static-hold $V^2=1/2$ alone collides flat acceleration and curvature (`SD-08D` open). |

---

## Part IV — Prospective Active-Maintenance Empirical Protocol (`M-ORB-PAD` Extension, `SD-04B`)

Extending [`unified_experiment_protocol.md`](unified_experiment_protocol.md) (`M-ORB-PAD`) and [`paper.md`](../paper.md) §6.1, two arms share identical prior transcripts across a secret mid-block coupling sign flip (`+1 <-> -1`): **Condition A** runs live four-case `(h, b, d)` pre-push predictions (`~1.0` target) with `DER-16571` sealed accounts; **Condition B** runs yoked passive replay (`1/2` / `0` predicted). Zero live trials are claimed; `IssuedSchedule` custody (`R1`–`R7`) is verified in [`../code/python/preregistered_tabletop_harness.py`](../code/python/preregistered_tabletop_harness.py).

---

## Four-Point Claim Hygiene Summary

1. **What this program supports:** On declared `Terms`, `43` Lean `4.33.0` theorems in [`EnactedProcessCalculus.lean`](../lean4/EnactedProcessCalculus.lean) (`15 []`, `10 [propext]`, `18 [propext, Quot.sound]`, `0 Classical.choice`, `0 sorryAx`) and `7/9` zero-float Python tests in [`sustained_difference_calculus.py`](../code/python/sustained_difference_calculus.py) (within `308` theorems across `13` Lean modules and `20` Python suites) establish `CNOT`-echo/swap separation, `Z^{\otimes 5}` & `C_5` Bell separation (`B=6` vs `4`, `v>2/3`), `(Q,W,F)` flag coherence, `4`-phase Lean / `6`-angle Python visibility, & calculated Rindler/Schwarzschild static-hold `V^2=1/2` collision, permanent selective closure (`[2,3,4,5,6]` vs `[2,3,4,5]`), covariant $D' = H_2 D H_0^{-1}$ vs section rank (`1` vs `0`) & nonlinear $\Pi$, active drift/noise laws, genuine `S_3` 12-dim interferometer (`p_+=1/2` vs `1`, `36/36`), 5-way transport separation, integer/rational stiffness with mass ratios, and continuity/adverbial separation, extended by `SD-08B`, `SD-07`/`UM-02`, `UM-06A`, and `CH-12`/`UM-09`/`UM-06`.
2. **What this program does not support:** It does not derive continuum QFT, 3+1D Einstein equations (`SD-08C`), geometry-derived two-arm transport (`SD-08D`), `OWE-10704`, or constitutive acquaintance (`SD-08A`, `CH-11`, `UM-07`, `OWE-11005`) without external `Terms`, and reports zero live trials (`CH-01`, `GR-08`, `QP-03`, `SD-04B`).
3. **The narrowest defensible claim:** Under typed `Terms` (`Phase`, `Obstruction`, `Active Continuation`, `R(T_gamma)`), the 12-dim enacted calculus exhibits interference preservation, permanent selective closure, gauge-covariant defects, `S_3` transport, and stiffness shifts without collapsing domains (`N2`) or passing semantic mutants.
4. **The next test needed:** Replay [`check_unified_package.py`](../code/python/check_unified_package.py) `--verify-history` and [`verify_capstone_recertification.py`](../code/python/verify_capstone_recertification.py) `--self-test --verify-receipt` across all `20` Python suites and `13` Lean `4.33.0` modules (`308` public theorems, `62` rows, `0 CANDIDATE`), then test shared-complex coupling under [`capstone_contract.md`](capstone_contract.md) (`S4b`: `SD-08D` / `OWE-10711`).
