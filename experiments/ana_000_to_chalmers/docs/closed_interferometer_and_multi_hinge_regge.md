# Closed-Interferometer SR vs. GR Holonomy & Multi-Hinge Discrete Regge Calculus (Slice M2)

**AuthorityEffect:** None. · **Lean `4.33.0`:** [`../lean4/ClosedInterferometerRegge.lean`](../lean4/ClosedInterferometerRegge.lean) (`import Init`, `16` theorems, `0 Classical.choice`, `0 sorryAx`)
**Python & Receipt:** [`../code/python/closed_interferometer_regge_audit.py`](../code/python/closed_interferometer_regge_audit.py) · [`../evidence/closed_interferometer_regge_receipt.json`](../evidence/closed_interferometer_regge_receipt.json)
**Swarm (`5/5` `VERIFIED`):** [`../manifests/m2_sr_gr_holonomy_manifest.json`](../manifests/m2_sr_gr_holonomy_manifest.json) · [`../evidence/m2_sr_gr_holonomy_swarm_receipt.json`](../evidence/m2_sr_gr_holonomy_swarm_receipt.json)
**Ledger:** [`SD-02A`](../paper_claim_ledger.md#sd-02a), [`SD-05A`](../paper_claim_ledger.md#sd-05a), [`SD-05B`](../paper_claim_ledger.md#sd-05b), [`SD-06A`](../paper_claim_ledger.md#sd-06a), [`SD-06B`](../paper_claim_ledger.md#sd-06b), [`SD-08A`](../paper_claim_ledger.md#sd-08a), [`SD-08B`](../paper_claim_ledger.md#sd-08b), [`SD-08C`](../paper_claim_ledger.md#sd-08c), [`SD-08D`](../paper_claim_ledger.md#sd-08d), [`CH-06`](../paper_claim_ledger.md#ch-06), [`GR-04`](../paper_claim_ledger.md#gr-04)

---

## 1. Scope and Declared `Terms`

Whereas Wave 8 ([`../lean4/EnactedProcessCalculus.lean`](../lean4/EnactedProcessCalculus.lean)) collided Rindler and Schwarzschild at static-hold $\Delta\tau = 1/4, V^2 = 1/2$, Slice M2 checks on declared `Terms` (`Terms`, `supplies_terms`, `holds_on`): (1) closed 4-leg holonomy separation **under an assigned $S_3$ connection and calibrated recombination phase** ([`SD-08B`](../paper_claim_ledger.md#sd-08b)), (2) the Carroll `95/512` vs `0` radial boost-connection rectangle benchmark, and (3) scoped 3-hinge Bianchi uniqueness modulo $\operatorname{im} B^\top$ ([`SD-06B`](../paper_claim_ledger.md#sd-06b)), while keeping `OWE-10704..10706`, [`SD-08A`](../paper_claim_ledger.md#sd-08a), [`SD-08C`](../paper_claim_ledger.md#sd-08c), and geometry-derived two-arm transport / phase calibration ([`SD-08D`](../paper_claim_ledger.md#sd-08d)) `OPEN_BRIDGE`.

---

## 2. Closed 4-Leg Interferometer & Radial Boost Benchmark (`SD-08B`, `SD-08D`)

`ClosedInterferometerLoop` supplies four timelike Minkowski legs (`splitLeg`, `upperTravelLeg`, `holdLeg`, `lowerRecombLeg`, $\Delta\tau^2 + \Delta x^2 = \Delta t^2$, closed $(\Delta t, \Delta x)$) plus an **independently supplied** connection $A \in S_3^4$ and `recombPhase`. Four-vertex regaugings $g \in S_3^4$ (`6^4 = 1,296`) act by $u'_{v\leftarrow u} = g_v u_{v\leftarrow u} g_u^{-1}$, conjugating $K(A) = u_{\mathrm{lower}}u_{\mathrm{hold}}u_{\mathrm{upper}}u_{\mathrm{split}}$ (`plaquette_holonomy_regauge_conjugation`):

| Loop / Control | Kinematics & Static-Hold Context | Assigned `S_3` & Phase | Readout Across `1,296` Regaugings |
| --- | --- | --- | --- |
| `srBoostDiamondLoop` (`sr_boost_diamond_zero_curvature_holonomy`) | Flat Minkowski $(65,39,52) + (65,-25,60)$ vs $(65,-39,52)+(65,25,60)$ ($\Delta\tau=-16$, $V^2=1/2$) | Coboundary $(s_{01},s_{12},s_{12},s_{01})$ ($K=e$, `3` fixed pts) | `4*p_+ = 4` (`p_+ = 1`) |
| `grTidalPlaquetteLoop` (`gr_tidal_plaquette_regauging_invariant`) | Flat Minkowski legs $(13,5,12)+(13,-5,12)$ vs $(13,0,13)+(13,0,13)$ ($\Delta\tau=-2$, satisfying $\Delta\tau^2+\Delta x^2=\Delta t^2$, not curved geodesics); static-hold $V^2=1/2$ (`r_1=4/3, r_2=16/7`) & $S_3$ supplied independently (`SD-08D` open) | $K=[s_{01},s_{12}]=c_{021}\ne e$ ($K(A^g)\in\{c_{012},c_{021}\}$, `0` fixed pts) | `4*p_+ = 2` (`p_+ = 1/2`; abelian `signS3` shadow gives `1`) |
| `srLegsWithGrConnLoop` / `grLegsWithSrConnLoop` / `srFlatPhasePosILoop` (`interferometer_reads_assigned_connection_and_phase_controls`) | Swapped connections or `recombPhase = i` | Exchanged `conn` or `i` phase | `srLegsWithGrConn`: `p_+=1/2`; `grLegsWithSrConn`: `p_+=1`; `i`-phase: `p_+=1/2` |
| `eraseConnection` (`erased_connection_loses_holonomy_and_detector_readout_recovery`) | Drops `conn` (`eraseConnection srBoostDiamondLoop = eraseConnection srLegsWithGrConnLoop`) | `conn` erased | `0` decoders recover `K` (`e` vs `c021`) or `4*p_+` (`4` vs `2`) |

- **Carroll Radial Boost-Connection Rectangle (`carroll_radial_boost_rectangle_rindler_zero_vs_schwarzschild_95_512`):** On $ds^2 = -N(\ell)^2 dt^2 + d\ell^2$, integrating $\omega^{\hat{0}\hat{1}} = N'(\ell)\,dt$ around $[\ell_1,\ell_2]\times[0,1]$ gives $a - a = 0$ on Rindler vs $\frac{1}{2(4/3)^2} - \frac{1}{2(16/7)^2} = \frac{9}{32} - \frac{49}{512} = \frac{95}{512} \ne 0$ on Schwarzschild ($r_s=1$). Deriving two-arm transport and calibrated phase from metric geometry stays [`SD-08D`](../paper_claim_ledger.md#sd-08d).
- **Thomas-Wigner `2×2` Coboundary (`thomas_wigner_flat_holonomy_factors_as_pure_coboundary`, `rindler_matches_single_edge_hold_not_tidal_2cell`):** Orthogonal $SO^+(1,2)$ boosts ($\cosh\eta=5/4, \sinh\eta=3/4$) yield spatial rotation $(\cos\theta,\sin\theta)=(40/41,-9/41)$. On any contractible `2×2` `GridBoard G` with unit cell holonomies, edges factor through `gridPotential` with perimeter `L.one` across all `9`-site vertex regaugings.
- **`π`-Phase Sign-Aliasing (`tagged_pi_alias_and_orientation_boundary`):** *Task:* separate $+a$ from $-a$ under `flipContrast`; *Comparison class:* `taggedSense a tag b : SignedContrast × T` under locked (`free=false`) vs free (`free=true`) two-frame selection; *Score/cost:* zero alias collisions (`NoPiAlias a tag free` iff `a != .zero` and `(free = false \/ tag false != tag true)`; quarter-turn reflection fixes `{0, pi}`, swaps `{pi/2, 3pi/2}`).

---

## 3. Multi-Hinge Regge Complex, Scoped `SD-06B`, and `OWE-10704..10706` (`SD-08C`)

1. **3-Hinge Bianchi Uniqueness & `im B^T` Kernel (`multi_hinge_bianchi_identity_and_stiffness_uniqueness`, `bianchi_im_bt_kernel_witness_and_load_distinguishability`):** `MultiHingeReggeComplex` satisfies $B(d_0\phi)=0$ ($B(k)=k_0+k_1+k_2$). For $\alpha_i > 0$, any existing `BianchiStationary3` solution is unique (`k1=k2`) and distinguishes loads **strictly modulo $\operatorname{im} B^\top = \{(c,c,c)\}$**: at unit stiffness and $\kappa_0=(0,0,0)$, loads `(0,0,0)` and `(1,1,1)` share equilibrium `(0,0,0)` (differing only in Lagrange multiplier `0` vs `1`), whereas $T_1 - T_2 \notin \operatorname{im} B^\top$ forces $k_1^* \ne k_2^*$.
2. **4-Simplex Cochain Closure (`closed_interferometer_regge_audit.py`):** Exact rational $d_2 \circ d_1 = 0_{5\times 10}$ on `(5, 10, 10, 5)` 4-simplex operators.
3. **Unconstrained Species Ratio (`multi_hinge_bianchi_identity_and_stiffness_uniqueness`):** Under $\alpha > 0, \tau \ne 0, m_a, m_b \ne 0$ (`ratEqNonzeroDen` rejects $m=0$), equal shift $(\kappa_0 - k^*_a)/m_a = (\kappa_0 - k^*_b)/m_b$ holds iff $g_a m_b = g_b m_a$ (`1/2 = 1/2` at `(4,5,3),(2,3),(4,6)` vs `1/200 != 1/2` at `m_b=600`; plus exact `CH-06` $\nu_e=1/24$ and `GR-04` $D_1 \ge c^2\ln(R)/a_{\max}$).
4. **Mainline Fences (`OWE-10704..10706`):** `OWE-10704` action scaling `s > 0` leaves stationary hinges invariant (`multi_hinge_preserves_owe10704_scale_freedom_and_owe10705_zero_alpha_degeneracy`); `OWE-10705` $\alpha=0$ leaves zero-load hinges degenerate and permits zero unconstrained solutions for nonzero $l_i$; `OWE-10706` / `SD-08C` sub-triangulations `refinementRA` (`[8,8,8,8]`, defects `(2,2,2,2)`) and `refinementRB` (`[4,8,12,8]`, `(3,1,2,2)`) share `coarseProject=(8,8)` and `RefinementBianchi` while diverging on quadratic curvature energy (`16 < 18` ticks, `1/64 < 9/512` turns), requiring an external regulator `terms R_A = 2 + terms R_B`.

---

## 4. Four-Point Claim Hygiene Summary

1. **Supports:** On declared finite rational/algebraic **terms**, Lean `4.33.0` (`16` theorems, `0 Classical.choice`, `0 sorryAx`) and Python check all [`SD-08B`](../paper_claim_ledger.md#sd-08b) closed-loop `S_3` / `QSqrt2I` separations (`1,296` regaugings, swap/`i`-phase/`eraseConnection` controls), Carroll `95/512` vs `0` boost rectangle, `2×2` Thomas-Wigner `(40/41,-9/41)` coboundaries, [`SD-06B`](../paper_claim_ledger.md#sd-06b) Bianchi uniqueness modulo `im B^T`, nonzero-mass species ratio, and `OWE-10704..10706` fences (`16 < 18`).
2. **Does not support:** Deriving two-arm transport or independent phase calibration from metric geometry ([`SD-08D`](../paper_claim_ledger.md#sd-08d)), 3+1D continuum Einstein/QFT convergence ([`SD-08C`](../paper_claim_ledger.md#sd-08c)), bare $G/\hbar$ scales (`OWE-10704`), dark-copy exclusion ([`SD-08A`](../paper_claim_ledger.md#sd-08a)), or unperformed clock flights ([`GR-08`](../paper_claim_ledger.md#gr-08)).
3. **Narrowest claim:** Under an assigned $S_3$ connection and calibrated recombination phase, `1,296` vertex regaugings preserve disjoint `K=e` vs `K=c021` classes and readouts on flat-leg loops; positive-definite 3-hinge stiffness fixes Bianchi-stationary backreaction modulo `im B^T` up to external scale and refinement `Terms`.
4. **Next test needed:** Run `py -3.12 experiments/ana_000_to_chalmers/code/python/closed_interferometer_regge_audit.py -v` and `py -3.12 experiments/ana_000_to_chalmers/code/python/check_unified_package.py --verify-history` offline.
