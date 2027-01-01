# From the first distinction to a Regge hinge

Start with two ends exchanged by a swap. Choose either end and call it positive. Now ask whether a trip that brings you back to the same place must bring you back with the same reading. Run the five-rung example from the repository root:

```console
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p engine_quantum_physics --bin regge_walk
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p engine_quantum_physics --lib regge_walk::
```

| Rung | Terms supplied | What the calculation gives |
| --- | --- | --- |
| 0. Pair | One unpointed pair with a fixed-point-free swap. | Each end has a partner. The swap exchanges the two choices of starting end. |
| 1. Edge | Choose an end, integer readings +1 and −1, and a direction of travel. | The directed difference is −2. Reversing direction gives +2. Both have ℓ¹ cost 2. |
| 2. Triangle | Join three oriented edges. Supply integer edge offsets or, separately, signs that tell a reading whether to reverse. | Tree gauge can erase two edge labels. The third records the signed sum for offsets or the product for signs. Attaching a flat face imposes one further equation on that return. |
| 3. Tetrahedra | Give each edge length 1 and glue five regular tetrahedra cyclically about an edge. | The angle left over is `2π − 5 acos(1/3)`. The old example also assigns spin 1 to each of six edges. Each face then permits coupling two spin-1 labels to spin 1. |
| 4. Four-simplices | Glue five regular four-simplices cyclically about a triangle. | The signed angle is `2π − 5 acos(1/4)`. Multiplying by the hinge area `√3/4` gives its local Regge action contribution. |

## What survives a change of description?

Orient the edges as 01, 12 and 20. For integer labels `(a,b,c)`, subtract the vertex gradient of `(0,a,a+b)`. The new labels are `(0,0,a+b+c)`. Every vertex gradient sums to zero around the rim, so the triangle inequality gives a lower bound of `|a+b+c|` on the ℓ¹ norm of every representative. The displayed gauge attains it. Using the first edge's unit, `(2,0,0)` leaves 2 and `(2,2,−4)` leaves 0.

For sign transport, try `(−,+,+)`. Reversing the convention at a vertex changes two incident signs. Their product around the cycle stays negative. After fixing the tree edges to + and contracting that tree, one vertex and one negative return loop remain. Start at +. After one traversal the readout is −. After two it is +. On the same rim, `(−,−,+)` contracts to a positive loop and both returns read +.

The memory task is to report the endpoint sign after any number of complete traversals from a **fixed initial sign**. A deterministic machine on the negative loop must distinguish the empty history from the one-traversal history because their required outputs already differ. A toggle supplies exactly those two states, hence one bit is necessary and sufficient. On the positive loop a one-state machine suffices. The Rust tests enumerate all eight edge assignments under all eight vertex frame changes.

The hollow triangle has two flat sign classes. Filling it with a face and requiring the boundary product to be + leaves one. Equivalently, the dimension of H¹ over the two-element field drops from one to zero. Keeping a negative boundary on the filled triangle would describe face curvature. Even on the hollow triangle the connection itself can be trivial. This is the finite content behind the question about making the obstruction disappear.

## Where geometry enters

The sign and integer labels do not specify lengths or incidences of higher simplices. For each regular star, the hinge is joined to a ring of five vertices. Each consecutive pair, including the last and first, completes one simplex. The Rust walk measures each incident angle using the repository's metric routines and subtracts their sum from a full turn. Five equilateral triangles about a vertex leave π/3. Six close flat. In the five-cell examples the 3D edge deficit is positive and the 4D triangle deficit is negative. Doubling all lengths preserves the angles and multiplies the 4D area and signed contribution by four.

GR-002 also averages five copies of the absolute 4D deficit with five stipulated zeros and divides by the first edge's unit. The executable prints this diagnostic separately from the signed action. A rule selecting these stars or this averaging measure from the primitive, a continuum limit, and a physical or experiential interpretation remain open.

## Can a metric produce the sign reversal?

Keep one triangle and its six-sector link fixed. In each four-simplex give the four edges out of hinge vertex 0 unit length. Give the edges between their tips squared length 2, except for the link edge whose squared length is `s`. The two hinge directions are orthogonal to the two normal legs. The normal legs have unit length, so the cosine of their angle is `1 − s/2`. The copied Anomalon code reconstructs this normal Gram matrix from the shared edge table, computes each exact rotation, and composes the six in order.

| Squared link lengths in cyclic order | Total normal angle | Return on the normal plane | From a fixed normal vector |
| --- | --- | --- | --- |
| 4/5, 2/5, 2, repeated twice | 2π | identity | One or two circuits give the starting vector. |
| 2 on all six edges | 3π | half-turn | One circuit negates the vector. Two restore it. |

In the first metric the acute angles with cosines 3/5 and 4/5 are complementary. Together with a right angle they make π per triple. In the second metric all six sectors are right angles, giving signed deficit −π. In a hinge-adapted frame the second return is exactly `diag(1,1,−1,−1)`. Changing local frames conjugates the based return, preserving its order. The tests also use frames that mix a hinge axis with a normal axis. These are two realizations of the earlier sign readout in finite Regge geometry. Both require the supplied metric, link, gluing convention and choice of vector to read.

For the regular five-sector example the Anomalon library independently encloses the signed angle from rational squared lengths. Its interval, rounded outward to thousandths, is [−0.308, −0.307] radians. The six-sector return matrices use exact rational arithmetic.

### Beyond involutions, spin lifts, and readout families

1. **Non-involutory metric return ($U \ne U^{-1}$).** Both six-sector returns in the table above ($I_2$ and $-I_2$) are involutions ($U = U^{-1}$), so they cannot detect an inverted gluing or transport orientation convention. Choosing six identical sectors with rational cosine $3/5$ and sine $4/5$ yields $U = R(3/5, 4/5)^6 \ne R(3/5, 4/5)^{-6} = U^{-1}$. Checking a generic return requires tracking oriented loop reversal ($U_{\mathrm{rev}} = U^{-1}$), local-frame conjugation ($P U P^{-1}$), and the sign linking the summed sector angles to the signed deficit angle.
2. **Normal-plane rotation vs $\mathrm{Spin(2)}$ lift.** In $SO(2)$, the normal-plane half-turn `diag(1,1,-1,-1)` has order 2. Under the double cover $\mathrm{Spin(2)} \to SO(2)$ ($u \mapsto u^2$ on the complex normal plane), either lift of $-1$ (such as $i \in \mathrm{Spin(2)}$ with $i^2 = -1$) has order 4. Keeping classical vector returns distinct from spin lifts surfaces the required representation choice at the quantum-mechanics interface without claiming a spin-statistics theorem.
3. **Declared readout-family memory.** The one-bit memory result above is scoped to a fixed initial sign and exact endpoint sign readout. For a general declared readout and continuation family, two histories require distinct internal states only when an allowed continuation distinguishes their outputs. Under exact full-vector readout, a finite-order rational rotation generates a finite orbit, whereas an irrational rotation can require infinitely many distinguishable exact states; tolerance and finite-horizon bounds change that state requirement.

### Non-Abelian DFM, Horizon Read-Back, and Overlap Mismatch Controls

All finite extensions below hold **only on their supplied terms** (`AuthorityEffect: None`) and keep formal distinction, structural obstruction, operational specification, and performed witnessing separate:

- **Non-Abelian Borel DFM and spanning-tree residual ledger (`src/gr_l1/domain/cochain/nonabelian_dfm.py`):** Extends the triangle sign/integer tree gauge above to exact $2\times 2$ rational matrices (`Mat2Q`) and the Borel subgroup $B_2(\mathbb{Q}) = T \ltimes N$ (`B2Matrix`) on finite connected carrier graphs (`FiniteCarrierGraph`) and the $P_5$ incidence poset:
  - Punctured-diamond classification (`GaugeTrivial`, `FlatNontrivial` Local-Green/Global-Red, `Curved` face $f_0$), two-stage hierarchical dressing ($u_N : V \to N$ reducing tree edges to $T$, followed by $u_T : V \to T$), and $T_1 \to T_2$ intertwiners preserving cycle traces and determinants.
  - Incidence DGA curvature $K = bA + A \cup A$ and discrete Bianchi identity $D_A K = bK + A \cup K - K \cup A = 0$ on $P_5$ under Stage 1 and Stage 2 gauge shifts, plus the three-layer `QM-207..211` `residual_import_ledger` separating finite invariants, Cauchy/algebraic completions, and residual structural imports.
  - **2026-10-21 `ravera_dfm_dossier.md` errata & open fence:** Per the audited Unified DAG errata (`TFQ-1135`, `TFQ-1136`, `TFQ-1106`, `TFQ-1130`, `TFQ-1131`, `DFM-CODE-PATHS`), the Lean 4 Bianchi/triangle/Gribov claims are scoped down to their actual finite matrices/abelian slices, while **`TFQ-1137` (`DFM-REGGE-GRAVITY-FENCE`) remains `OPEN`** (constructing a full 4D Regge complex with edge-derived hinge transport and $\mathrm{Spin}^+(1,3;\mathbb{Q}(i))$ spin-frame dressing preserving the discrete Dirac action is uncompleted).
- **Finite horizon report-fibre, LGGR, and observer-refinement budget (`src/gr_l1/domain/presheaf/horizon_report_fibre.py`):**
  - `DER-12800` / `DER-12802`: Separates bulk state reversibility ($U$ with supplied two-sided inverse) from outside report read-back ($g(r(x)) = x$), verifying `readBack_after_step_iff`, fibre-size and collision-pair preservation under reversible bijections, merge non-injectivity, and the $2\times 2$ integer Hadamard inverse obstruction ($\det = -2$, $K^2 = 2I$, requiring a $1/2$ coefficient extension). Finite constructive models only; no claim is made on astrophysical black holes, Hawking radiation, or Page curves.
  - `LGGR` & $n^2$ observer refinement: Constructive finite models of `ExactLGGRWitness` (diagnostic invariant on zero-related states while global observable separates them), reverse quotient factoring $R(\text{fine}) \to R(\text{coarse})$, no-forward-factor under strict refinement, the $s + |\mathrm{Rel}(s)| \le n^2$ pair budget, $\mathbb{N}$-prefix non-attainment (`ghost_unrealized`), and explicit `ScopeFence` (`frozen_directed_colimit_claimed=False`, `topology_or_physics_claimed=False`).
- **Checked presheaf projections and mismatch:** The 3D and 4D fixtures supply two top simplices, two selected shared vertices, and a map to the four-event causal diamond. The incompatible fixture has zero Hasse restriction defect and shared-past mismatch two under entrywise distance. Relabeling permutes the pairs and applies the same basis permutation to both marginals. The optional DFM LP certifies a separate fit on its declared edge order and spanning-tree gauge. The general signed coupling remains open. [Implementation](src/gr_l1/application/pipelines/presheaf_lp_coupling.py)
- **One signed triangle:** Triangle `(0, 1, 2)` on the 4-simplex boundary has two cofaces. The repair variables sit on the three oriented edges, and the linear map is the face-inclusion defect of the supplied charts. Agreeing charts certify cost `0`. Charts `(1, 0, 0)` and `(0, 0, 0)` certify cost `1`. The returned repair is the defect minus the equal residual `(s/3, s/3, s/3)`. Relabeling that representative, and reversing both orientation signs, carries the repair and its constant witness by one signed permutation. An unconstrained fresh optimum need not. Charts `(-2, -1, 2)` and `(0, 0, 0)` keep cost `1` under signs `(1, 1)` and `(-1, -1)`. The verdict stays `obstructed`. A supplied repair matrix is refused. The unsigned patch-label fit still moves from `0` to `4` when the smaller label swaps states, while the Hasse sum stays `4` and the shared-past distance stays `2`. That fit is not repaired here. The S4b inlet solve is not a consumer. AuthorityEffect: None. [Tests](code/tests/test_signed_triangular_overlap.py)
- **Indirect comparison-map references & quarantined sources:** `QM-229` weak-field PPN (`regge_gravity_ghz_chern_control.py` — naming trap containing zero Regge calculus), `QM-218` Page–Wootters clock dressing, `DER-12801` 20-qubit HaPPY min-cut (340 equalities vs 40 unit deficits, negative control), and `WittenPairing` are comparison-map references only. `fm/lean/Studies/ReggeWdwCore.lean` and the 11 Tier D `omega_general_relativity` scaffolds remain quarantined/excluded. Parallel M2 (`GR002`: `ReggeFiniteAction.lean`, `RaveraDfmCartanRegge.lean`, `HorizonReportFibre.lean`, `ObserverRefinementAndLGGR.lean`, `WittenSpectralPairing.lean`) and M3 (`gr_l1.infrastructure.rust_bridge` extensions) track Lean and Rust parity separately.

### Edge-derived ordered dual-cell word

Supplied terms: two triangles with squared edge lengths `1`, `1`, and `4/5`. The cosine at each unit corner is `(1 + 1 - 4/5) / 2 = 3/5`, and the complementary sine is `4/5`. Base point `0`. Orientations `+1` and `+1`. The first hinge plane is the base frame. The path to the second hinge is triangle `0-3-4`, a rotation in the coordinate plane `(1, 2)`. Multiplication order is `T U T^{-1}` on hinge 1, then the same form on hinge 2.

The word whose two hinge rotations are both those cosine-law matrices has product

`[[-3/125, -608/625, -144/625], [96/125, 81/625, -392/625], [16/25, -24/125, 93/125]]`.

That product is not the identity. The comparison class “edge-derived orthogonal dual 3-cell words on one closed curved complex” stays unresolved. An algebraic control that places the second rotation at `T^{-1} U^{-1} T` does multiply to the identity. On that control, omitting the second transport and reversing the second orientation each leave a non-identity product. The rational boost with diagonal `5/4` and off-diagonal `3/4` is refused with `NON_ORTHOGONAL_FACTOR`. The Freudenthal scalar derivative still prints `sqrt(3)/2 + 1`, and that printed value equals `1 + sqrt(3)/2`. The scalar counterexample function is unchanged.

The S4b detector transport is a Lorentzian normal-plane rotation and stays outside this checker. `TFQ-1137` stays `OPEN`. AuthorityEffect: None.

Parent revision `c61c0ecac22947e1feecb4d562ad19eec405d29c`. Executable check from `experiments/general_relativity`: `py -3.12 -m pytest code/tests/test_dual_cell_word.py` (2 passed). Source inspection: `ordered_dual_cell_bianchi_word` multiplies the supplied orthogonal factors as `∏_h T_h U_h^{σ_h} T_h^{-1}`. [Word](src/gr_l1/domain/regge/dual_cell_word.py) · [Test](code/tests/test_dual_cell_word.py)

### One checked nonlinear edge step

The independent checker reads bound intervals for one interior-edge step and recomputes `g + B s`, the signed hinge action, and the absolute curvature mass from those supplied intervals. It does not derive the intervals from the offsets. Acceptance requires both residual enclosures to keep a strict sign and the whole after enclosure to lie strictly closer to zero, on a branch certificate for the declared interval. The exact primal–dual result covers the weighted one-row model `F0 + J z` only. On inlet `349/10`, the measured step from `1/8` to `1/10` is accepted, and the step from `1/10` to `1/5` is refused with `NOT_IMPROVING`. A float endpoint, the wrong sheet, a step outside the declared interval, and the degenerate window `[5/2, 7/2]` are refused. The residual derivative stays unenclosed. AuthorityEffect: None. [Checker](src/gr_l1/domain/regge/regge_update_checker.py) · [Test](code/tests/test_regge_update_checker.py)

### Generated boundary fillings

Vertices `(0, 1, 2)` carry the counting inner product. The held-out connected filling `(2, 1, 1)` is fixed before its residual. Product preparations `(1, 0, 0)`, `(0, 1, 0)`, and `(1, 1, 0)` obey `(-1, -1, 1) = 0`. Direct residuals are `0`, `(0, 0, 1)`, and `(0, 0, 2)`. The residual Gram has rank `1`, so this generated family is not complete. The in-span control is complete, and `diag(1, -1)` is refused with `INDEFINITE_GRAM`. Unexamined fillings stay open. AuthorityEffect: None. Source lines 237–263 at `c216f62153`. Check: `py -3.12 -m pytest code/tests/test_boundary_filling.py` (5 passed). [Witness](src/gr_l1/domain/presheaf/boundary_filling.py)

### Gluing detection, repair, and loss

The ring is `Q` and the weights are `1`. Filling the hollow old triangle with face `(0, 1, 2)` gives connecting class `1` for the datum `(1, 0, 0)`, old-face closure defect `1` and certified `ℓ¹` residual `1`. Filling the face drops `H¹` from `1` to `0` and does not change that residual. For the separate attachment of face `(0, 1, 3)` alone, an extension by zero on edges `(0, 3)` and `(3, 1)` keeps the old readings and exposes new-face defect `1`. Setting `(3, 1)` to `1` removes that defect. Restriction kills `(0, 0, 0, 1, 0)`, and that kernel datum is what changes the new-face defect. The triangle control keeps `φ = 1` while `H¹` drops, and the loss cocycle sends `φ` from `2` to `0`. General repair stays open. AuthorityEffect: None. Source lines 265–290 at `c216f62153`. Check: `py -3.12 -m pytest code/tests/test_gluing_detection.py` (4 passed). [Witness](src/gr_l1/domain/cochain/gluing_detection.py)

### One curved-hinge spin dressing

Hinge `(0, 1, 2)` in the rational-boost star has boost `((257/32, 255/32), (255/32, 257/32))`. The polynomial residual is `0`, the matrix differs from the identity, and flatness is not certified. Lifts over `Q(sqrt(2))` of Doppler factors `2`, `4`, and `16` project onto the metric boosts `(5/4, 3/4)`, `(17/8, 15/8)`, and `(257/32, 255/32)`. The Dirac action on the probe is `-1 + (1/4)sqrt(2)` before and after the joint change of spinors, frames, and connection. Changing only the first connection moves it to `-(1/2)sqrt(2)`. The flat-star control is certified flat at 32 bits and is excluded from this witness. `TFQ-1137` stays open. AuthorityEffect: None. Source lines 142–155 at `c216f62153`. Check: `py -3.12 -m pytest code/tests/test_curved_hinge_dirac.py` (2 passed). [Witness](src/gr_l1/domain/regge/curved_hinge_dirac.py)

### Kasner slab at three meshes

The `t = 1` reference has Ricci `0` and Kretschmann `64/27`. Meshes `2`, `4`, and `8` on `[1, 2]` share the boundary `660561/1048576`. The node and cell stencils discretize the scalar equation `u'' = (10/9)u^4` satisfied by `u=t^(-2/3)`. Their grid states have gaps `33/1024`, `1/128`, and `1/512`. Vacuum also requires `(u′)²=(4/9)u⁵` along a solution of this scalar equation. The grid comparison leaves that constraint open. The report gives the midpoint profile sources and the cell stencil’s neighbor-averaged source separately. Slash and backslash combinatorial deficits are both `0`. The stencil-cost rows stay `1` and `7/5`. Sampled enclosures and solved grid states are stored separately. These levels do not establish continuum convergence, and they do not solve the unreduced hinge-deficit system. AuthorityEffect: None. Source lines 316–328 at `c216f62153`. Check: `py -3.12 -m pytest code/tests/test_kasner_refinement.py` (4 passed). [Witness](src/gr_l1/domain/regge/kasner_refinement.py)

### Null-cone clock at two cutoffs

The form is `ε(n, ℓ) = n + ℓ(ℓ + 1)`, with constraint `c_(1,0,0) - c_(2,1,0) = 0` and missing modes read as `0`. For `E = 4` the confining count is `10` at every pair with `N ≥ 4` and `L ≥ 1`, while the unconstrained count grows from `16` to `200`. The rational orthonormal family inside that sublevel has size `8` and supplies the Markov bound `8/3` at `Λ = 6`. The exact constrained rank on `ε ≤ 6` is `17`. A state allowed before truncation fails after `ℓ > 0` is dropped. These runs do not establish the limiting clock form. Roadmap D.1 stays open. AuthorityEffect: None. Source lines 82–89 and 343–350 at `c216f62153`. Check: `py -3.12 -m pytest code/tests/test_null_cone_clock.py` (2 passed). [Witness](src/gr_l1/domain/presheaf/null_cone_clock.py)

## Sources and replay

- Source integration provenance: read-only source revision `27f89173efe4a2d98ce0ec48a618f0800595de30` / integration base `origin/main` `a32f21cbe0aaa85cac3c776878ae75093d5aef25`, documented in [SOURCE_TRIAGE_2026-11-28.md](SOURCE_TRIAGE_2026-11-28.md).
- M4 Python domain, coupling, and test modules: [nonabelian_dfm.py](src/gr_l1/domain/cochain/nonabelian_dfm.py), [horizon_report_fibre.py](src/gr_l1/domain/presheaf/horizon_report_fibre.py), [presheaf_lp_coupling.py](src/gr_l1/application/pipelines/presheaf_lp_coupling.py), and [test_dfm_horizon_lggr_coupling.py](code/tests/test_dfm_horizon_lggr_coupling.py).
- Upstream DFM, black-hole report-fibre, and holonomy controls: [ravera_dfm_dossier.md](../../../../dag/derivations/24_dressing_field/ravera_dfm_dossier.md), [der_12800_report_fibre.md](../../../../dag/derivations/12_black_holes/der_12800_report_fibre.md), [der_12801_happy_mincut.md](../../../../dag/derivations/12_black_holes/der_12801_happy_mincut.md), [nonabelian_dfm_control.py](../../../archive/quantum_like_files/code/nonabelian_dfm_control.py), and [holonomy_bridge_control.py](../../../archive/quantum_like_files/code/holonomy_bridge_control.py).

- The [atlas map](../../../reconstruction_map.html) and [reconstruction wall](../../../reconstruction_wall.svg) locate the primitive. The [C2 report](../../../../dag/derivations/08_spine/unnamed_structure/record/C2/REPORT.md) gives the precise partner, orientation, and selection statements and their Lean dependencies.
- The [marked tree-gauge derivation](../../../../dag/derivations/06_wdp/der_64_wdp_marked_gauge_transport_and_tree_defect_invariance.md) and [DER-16442 triangle check](../../../../dag/derivations/integration/next_50_easy/results.md) record the return invariants.
- The [4D hinge drawing](../../../../education/003_mssn/_images/mss_21_discrete_4d_regge_curvature.svg) accompanies the [Regge lesson](../../../../education/003_mssn/levels/level_21_discrete_4d_regge_curvature.md). The DAG records [TFQ-1212](../../../../dag/derivations/26_fsp/tfq_1212_fsp_regge_deficit_action.md) as an imported assumption. [DER-12700](../../../../dag/derivations/03_finite_obstruction/gravity/der_12700_box_regge_action.md) derives a distinct action result for box cells.
- The Python implementation of the five-rung walk lives in [src/gr_l1/domain/regge/walk.py](src/gr_l1/domain/regge/walk.py) with tests in [code/tests/test_regge_walk.py](code/tests/test_regge_walk.py), configured via [pyproject.toml](pyproject.toml). The [GR-002 manuscript](constraint_closure_and_the_l1structure_of_physical_law.md) retains the broader $\ell^1$ constraint-closure paper and [src/gr_l1/domain/solvers/](src/gr_l1/domain/solvers/) houses the exact LP and obstruction solvers.
- The [Rust computations and finite controls](../../../../code/rust/sciences/physics/quantum_physics/gravity/regge_walk.rs) and the [runnable example](../../../../code/rust/sciences/physics/quantum_physics/entrypoints/regge_walk.rs) use the existing primitive-difference, holonomy, angular-momentum, and Regge libraries.
- The [metric-return calculation](../../../../code/rust/sciences/physics/quantum_physics/gravity/regge_walk/metric_return.rs) uses the [Anomalon interval solver](../../../../code/rust/sciences/physics/relativity/general_relativity/certified_dihedral.rs) and its [metric transport solver](../../../../code/rust/sciences/physics/relativity/general_relativity/metric_hinge_transport.rs). The 48 files in the copied source tree come from `anomalon/omega_engine/crates_rs/omega_general_relativity/src` at revision `f5c0b4c52e1c809aa97f8998efbc88df8fbebab2`. The local Cargo target compiles the two hinge modules directly from those files against Omega Codex arithmetic. The source copy retains the line endings of the Anomalon checkout.

# Regge Wall → α Conjecture

**Status Notice (2026-11-26):** The flat-wall boundary mechanism (`§6`) and numerical closeness to $137$ (`§3`) are **retired** as derivation evidence (the boundary $2\pi + 4n\pi$ term is an interior-angle convention artifact). What survives as an open modelling question is whether a specified defect dynamics, paired with an independently specified electromagnetic response, determines an effective coupling.

**Historical Image (operator):** The conjecture originally proposed that the fine-structure constant is the **total gap** accumulated by looking at a wall that stretches to infinity, tiled by **2-simplices**, with **Regge angle deficits** at the vertices — resolved at the **Planck edge length** — yielding

$$
\alpha_{\mathrm{QED}} \;\approx\; \frac{1}{137.035999\ldots}
$$

**AuthorityEffect:** `None`  
**Class:** Track-A climb conjecture / Track-B not discharged  
**Date:** 2026-08-02  
**Home package:** `002_constraint_closure_and_the_l1structure_of_physical_law`

---

## 1. Why this image is better than a pure number fit

Earlier climb (`42_alpha_from_topology.py`) produced a **bare** inverse coupling from a single 3-cycle:

$$
D = 1 - \frac{9}{\pi^2}\approx 0.088109,\qquad
\alpha_{\mathrm{bound}}^{-1} = \frac{4\pi}{D}\approx 142.622.
$$

That is **one tile’s leak**, inflated by an isotropic $4\pi$. The **gap**

$$
\alpha_{\mathrm{bound}}^{-1}-\alpha_{\mathrm{QED}}^{-1}\approx 5.586
$$

was story (“vacuum overhead”), not geometry.

Your new image says instead:

> $\alpha$ is not a local dial. It is an **infrared total** of **ultraviolet angular gaps** on an infinite **2-simplex wall**.

That states the open scaling question: whether local discrete residuals together with an independently specified electromagnetic response can determine a dimensionless coupling.

---

## 2. Minimal formal setup

### 2.1 Wall

Let $W$ be a 2-dimensional simplicial complex (a “wall”) with:

- edges of length $\ell_P$ (Planck scale — **declared** unit, not derived);
- faces = 2-simplices (triangles);
- vertices $v$ with combinatorial degree $k_v$ (number of incident triangles).

**Exhaustion:** finite walls $W_R$ (e.g. graph distance $\le R$ from an observer vertex $o$, or a rectangle $[0,R]\times[0,H]$ with $R\to\infty$).

### 2.2 Regge gap at a vertex (interior vs boundary turning)

For equilateral Euclidean face angle $\theta=\pi/3$, GR-002 (Definition 2.2; Hartle--Sorkin 1981) separates **interior** deficit angles from **boundary** extrinsic turning angles:

- **Interior vertex** ($v \in \mathrm{int}(W)$):
  $$
  \varepsilon_v = 2\pi - \sum_{\Delta \supset v} \theta = 2\pi - k_v \cdot \frac{\pi}{3} = \frac{\pi}{3}(6 - k_v).
  $$
- **Boundary vertex** ($v \in \partial W$):
  $$
  \tau_v = \pi - \sum_{\Delta \supset v} \theta = \pi - k_v \cdot \frac{\pi}{3} = \frac{\pi}{3}(3 - k_v).
  $$

| Location | $k_v$ | Angle quantity | Reading |
| --- | ---: | ---: | --- |
| Interior | 6 | $\varepsilon_v = 0$ | flat interior |
| Interior | 5 | $\varepsilon_v = +\pi/3$ | positive curvature (cone) |
| Interior | 7 | $\varepsilon_v = -\pi/3$ | negative curvature |
| Boundary | 3 | $\tau_v = 0$ | straight equilateral edge |
| Boundary | 1, 2 | $\tau_v = 2\pi/3,\ \pi/3$ | convex boundary corner |

Applying the interior $2\pi - \sum\theta$ formula at boundary vertices manufactures an extra $+\pi$ at every straight boundary vertex ($k_v = 3$). On a planar $n \times n$ equilateral rhombus wall ($\chi = 1$, interior deficit $0$, $4n$ boundary vertices):

| Mesh parameter $n$ | Interior deficit | Correct total ($\sum_{\mathrm{int}}\varepsilon_v + \sum_{\partial}\tau_v$) | Spurious $2\pi$-everywhere total |
| ---: | ---: | ---: | ---: |
| 1 | $0$ | $2\pi$ | $6\pi$ |
| 10 | $0$ | $2\pi$ | $42\pi$ |
| 20 | $0$ | $2\pi$ | $82\pi$ |

**Critical fact (Track B seed):**  
An **uncurved infinite equilateral triangulation of the Euclidean plane** has $k_v=6$ at every **interior** vertex, hence

$$
\sum_{v\ \mathrm{interior}}\varepsilon_v = 0.
$$

So **α cannot come from an uncurved flat wall**. Something must break flat six-valence:

1. **disclination density** (sparse $k\neq 6$ vertices);  
2. **non-equilateral** face angles (metric defect, not just combinatorial);  
3. **boundary / horizon term** (explicitly tracking $\tau_v$ separately from $\varepsilon_v$);  
4. **π-incommensurability residual** not equal to classical Regge $\varepsilon_v$ (transport $3/\pi$ vs discrete $N=3$);  
5. **hyperbolic / spherical** background (uniform $k\ge 7$ or $k\le 5$).

### 2.3 Three candidate summation laws (pick one to kill)

**Candidate A — total curvature (Gauss–Bonnet style)**

$$
\sum_{v \in \mathrm{int}(W_R)} \varepsilon_v + \sum_{v \in \partial W_R} \tau_v = 2\pi\,\chi(W_R).
$$

For every planar disk ($\chi(W_R) = 1$) at any edge scale $\ell_P$, the total is $2\pi$ regardless of tile count, so it does not converge to $1/137$ without a conspiratorial $c(R)$.

**Equilateral unweighted convergence restriction & hinge-partition sensitivity:**  
Because every nonzero equilateral interior deficit is an integer multiple of $\pi/3$, any exhaustion-independent, absolutely convergent unweighted sum $\sum_{v \in \mathrm{int}} |\varepsilon_v|$ can contain only finitely many nonzero terms; weighted sums, defect densities, or shellwise cancellations must declare their summation rule explicitly. Moreover, unweighted sums $\sum |\varepsilon_h|$ are not invariant under hinge partitioning: splitting a curved hinge of deficit $\pi/3$ and area $1$ into sub-areas $(1/4, 3/4)$ doubles the unweighted sum ($1/3 \to 2/3$ in units of $\pi$), whereas the area-weighted sum $\sum A_h |\varepsilon_h|$ remains $1/3$.

**Candidate B — curvature density (IR average)**

$$
\alpha
\;\stackrel{?}{=}\;
\lim_{R\to\infty}
\frac{\sum_{v\in W_R}|\varepsilon_v|}{\#\{\text{faces in }W_R\}}
\cdot \kappa
$$

for a declared normalization $\kappa$.  
This **can** converge if there is a **uniform defect density** $\rho$ (disclinations per Planck area):

$$
\alpha = \kappa\cdot\rho\cdot \langle|\varepsilon|\rangle.
$$

Then α is **defect density**, not a miracle number — falsifiable by measuring $\rho$.

**Candidate C — line-of-sight residual (your “wall stretching away from us”)**

Observer at $o$. Rays / discrete geodesics hit the wall in successive shells $S_n$ at distance $n$ (in edges). Each shell contributes a **gap** $g_n$ from angular defect seen under solid-angle or parallel-transport holonomy:

$$
\alpha
\;\stackrel{?}{=}\;
\sum_{n=1}^{\infty} g_n,
\qquad
g_n = g\big(\{\varepsilon_v:v\in S_n\},\,n\big).
$$

Example ansatz (purely provisional):

$$
g_n = \frac{c}{n(n+1)}\cdot \bar\varepsilon_n
\quad\text{or}\quad
g_n = c\,e^{-n/\xi}\bar\varepsilon_n.
$$

Need $\sum g_n = 1/137.035999\ldots$ with **$c,\xi$ not fitted to α alone**.

---

## 3. Link to the old $D = 1-9/\pi^2$ leak

The single-triangle transport deficit $D$ is a **local** gap on one 2-simplex cycle.  
The wall image says the continuum coupling is an **organized infinity of such gaps**.

Two consistent storylines:

| Story | Formula shape | Meaning |
| --- | --- | --- |
| **Bare then IR** | $\alpha^{-1}_{\mathrm{bare}}=4\pi/D\approx 142.6$, then wall renormalizes $\to 137$ | Wall = RG / vacuum overhead with geometric face |
| **α is the sum** | $\alpha=\sum g_n$ with $g_n$ built from Regge $\varepsilon$ and $D$ | No separate 142.6; 137 is the infinite sum directly |

Your wording (“total of the gaps … equals $1/137$”) prefers **story 2**.  
The old code preferred **story 1**. Both can live as dual candidates; only one can be true.

**Numeric anchors:**

| Quantity | Value |
| --- | ---: |
| $D=1-9/\pi^2$ | $0.088109347\ldots$ |
| $\alpha_{\mathrm{bound}}^{-1}=4\pi/D$ | $142.62244598\ldots$ |
| $\alpha_{\mathrm{QED}}^{-1}$ | $137.035999\ldots$ |
| inverse gap | $5.586\ldots$ |
| $\alpha_{\mathrm{QED}}$ | $0.00729735\ldots$ |
| $\alpha_{\mathrm{bound}}$ | $0.00701152\ldots$ |

*(Retired plausibility note, 2026-11-26):* Earlier notes pointed out that $\alpha_{\mathrm{bound}} \approx 0.00701$ and $\alpha_{\mathrm{QED}} \approx 0.00730$ lie within ~4% ($Z_{\mathrm{wall}} \approx 1.04075$). Without an independently derived electromagnetic response law, numerical proximity between a post-selected ratio and $1/137$ provides no supporting evidence.

---

## 4. Planck tiling: what “at infinity” must mean

Let $a=\ell_P$. Number of 2-simplices in a large region of continuum area $A$:

$$
N_\Delta \approx \frac{A}{A_\Delta},
\qquad
A_\Delta = \frac{\sqrt{3}}{4}\,a^2
\quad\text{(equilateral)}.
$$

If each simplex contributes an independent dimensionless micro-gap $\delta$ (not necessarily $\varepsilon_v$), naive total diverges:

$$
N_\Delta\cdot\delta \to\infty
\quad\text{as }A\to\infty.
$$

So **α cannot be an un-normalized sum over all faces of the universe**. It must be one of:

1. **density** (per face, per area, per solid angle);  
2. **renormalized** sum (only defects / only boundary / only line-of-sight);  
3. **limit of a ratio** (total gap / total measure);  
4. **convergent series in depth** $n$ away from the observer (wall perspective).

Your “wall stretching from us to infinity” strongly suggests **(4)**: an observer-relative convergent series, not a global extensive sum.

That is also **honest with no View-from-Nowhere**: α is a coupling **for an observer facing a wall**, not a god’s-eye integral over all simplices.

---

## 5. Worked toy: disclination gas on a flat wall

Suppose interior vertices are usually 6-valent, but with Poisson density $\rho$ of 5-valent disclinations (each $\varepsilon=+\pi/3$), neutralized by 7-valent partners (each $\varepsilon=-\pi/3$) so net topology stays planar.

Then mean **absolute** gap density is nonzero while total signed curvature can stay Gauss–Bonnet legal.

**Kill condition:**  
If $\alpha = \kappa\rho(\pi/3)$, then $\rho$ is fixed once $\kappa$ is fixed.  
$\kappa$ must come from **electromagnetism’s coupling to holonomy** (parallel transport of $U(1)$ phase around a plaquette), not from fitting $\alpha$.

Without that bridge, the wall only renames α as “defect density.”

---

## 6. Retired toy: pure boundary of a half-plane wall (convention artifact)

Earlier notes computed an $O(1)$-per-boundary-length deficit density $\lambda$ by applying the interior deficit formula $\varepsilon_v = 2\pi - k_v (\pi/3)$ to boundary vertices of an equilateral half-plane ($k_v = 3$). That calculation is **retired as a boundary-convention artifact**.

Under the extrinsic boundary turning formula $\tau_v = \pi - k_v (\pi/3)$, a straight equilateral half-plane boundary has $k_v = 3$, giving $\tau_v = 0$ at every boundary vertex:

$$
\lim_{L \to \infty} \frac{1}{L} \sum_{v \in \partial W_L} |\tau_v| = 0,
$$

consistent with the exact planar rhombus-wall check ($2\pi$ total Gauss--Bonnet turning vs spurious $2\pi + 4n\pi$). A straight flat-wall boundary produces zero turning density and cannot yield $\alpha$.

---

## 7. The π-gap that might actually be the “angle gap”

Classical Regge with equilateral Euclidean faces has **exact** $6\cdot(\pi/3)=2\pi$.  
There is **no** angular gap at six-valent vertices.

The only “π-gap” already in the estate is **transport vs continuum circle**:

$$
a=\frac{3}{\pi}
\quad\text{vs}\quad
\text{naive }1,
\qquad
D=1-\frac{9}{\pi^2}.
$$

That gap is **not** Regge $\varepsilon_v$; it is **incommensurability of $\pi$ with the discrete 3-cycle** under a declared amplitude map.

**Synthesis image (Climb):**

> Each 2-simplex carries a **micro π-leak** $D$ (or a function of $D$).  
> The infinite wall organizes those leaks into an observer series whose sum is $\alpha$.  
> Regge $\varepsilon_v$ modulates **when** a vertex amplifies or suppresses the leak (curvature = lens for the leak).

Formula sketch:

$$
g_n
=
D\cdot f(\bar\varepsilon_n)\cdot w(n),
\qquad
\alpha
=
\sum_{n=1}^\infty g_n.
$$

**Kill:** must derive $f$ and $w$ without looking at $137$.

---

## 8. Falsifiable checklist (so this stays science)

| # | Test | Pass looks like |
| --- | --- | --- |
| F1 | Flat perfect triangulation | Sum/density of $\varepsilon_v$ **cannot** alone yield α (interior 0) — forces defects, π-leak, or non-flatness |
| F2 | No free IR length | Series $\sum g_n$ converges with weights fixed by graph geometry only |
| F3 | EM bridge | Holonomy of a $U(1)$ phase on plaquettes couples to $\varepsilon_v$ or $D$ by a **stated** rule |
| F4 | Numerics | Finite $W_R$ sequence shows monotone approach to $1/137.035999$ within declared error |
| F5 | Uniqueness | Competing lattices (square, hyperbolic {3,7}) do **not** all “fit” by retuning |
| F6 | Running | $\alpha(\mu)$ vs energy scale has a lattice avatar (coarse-grain $W$) or the claim is only for $\alpha(0)$ |

Until F2–F4 are green, status is **`[CONJECTURE, MOTIF]`**.

---

## 9. One-line dual-track status

| Track | Statement |
| --- | --- |
| **A — Climb** | $\alpha$ is the infinite Regge/π-gap total of a Planck 2-simplex wall seen by an observer |
| **B — Kill (today)** | Perfect flat Regge interiors give $\varepsilon=0$; extensive sums diverge; $1/137$ not derived; old $142.6$ still needs an IR map; beautiful, not discharged |

---

## 10. Smallest code experiment (next fun block)

1. Build equilateral triangular mesh disk $W_R$ for $R=10,20,40,\ldots$  
2. Compute $\sum\varepsilon_v$, $\sum|\varepsilon_v|$, boundary-only sums, and shell sums $g_n$.  
3. Overlay a sparse disclination gas; plot partial sums vs $1/137$.  
4. Separately accumulate $D\cdot w(n)$ with $w(n)=1/(n(n+1))$ (telescopes to $D$) — note $D\approx 0.088\neq\alpha$.  
5. Record: **no fit knobs allowed** in the first pass; only declared geometric $w$.

Skeleton home: package `008 - Emergent Gauge…` + this note.

---

## 11. Closing

You imagined:

> a wall of 2-simplices to infinity; Regge gaps at the angles; Planck resolution; total gap $=1/137.nnn$.

The flat-wall boundary artifact and numerical closeness to $137$ are **retired**. What survives is the conditional modelling question: whether a declared defect dynamics, paired with an independently specified electromagnetic response, produces an effective coupling.  
The mathematical constraint is sharp: **flat uncurved equilateral Regge interiors have zero deficit and straight equilateral boundaries have zero turning**, so any candidate model must specify its **defects, weights, curvature, or series** explicitly — and the map to QED still needs an independent electromagnetic bridge.

**Difference was free. $\pi$ was not free. $1/137$ is still not free.**

`AuthorityEffect: None`
