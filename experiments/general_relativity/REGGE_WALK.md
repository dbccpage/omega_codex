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
- **Indirect comparison-map references & quarantined sources:** `QM-229` weak-field PPN (`regge_gravity_ghz_chern_control.py` — naming trap containing zero Regge calculus), `QM-218` Page–Wootters clock dressing, `DER-12801` 20-qubit HaPPY min-cut (340 equalities vs 40 unit deficits, negative control), and `WittenPairing` are comparison-map references only. `lean4/ReggeWdwCore.lean` and the 11 Tier D `omega_general_relativity` scaffolds remain quarantined/excluded. Parallel M2 (`GR002`: `ReggeFiniteAction.lean`, `RaveraDfmCartanRegge.lean`, `HorizonReportFibre.lean`, `ObserverRefinementAndLGGR.lean`, `WittenSpectralPairing.lean`) and M3 (`gr_l1.infrastructure.rust_bridge` extensions) track Lean and Rust parity separately.

### Edge-derived ordered dual-cell word

Supplied terms: two triangles with squared edge lengths `1`, `1`, and `4/5`. The cosine at each unit corner is `(1 + 1 - 4/5) / 2 = 3/5`, and the complementary sine is `4/5`. Base point `0`. Orientations `+1` and `+1`. The first hinge plane is the base frame. The path to the second hinge is triangle `0-3-4`, a rotation in the coordinate plane `(1, 2)`. Multiplication order is `T U T^{-1}` on hinge 1, then the same form on hinge 2.

The word whose two hinge rotations are both those cosine-law matrices has product

`[[-3/125, -608/625, -144/625], [96/125, 81/625, -392/625], [16/25, -24/125, 93/125]]`.

That product is not the identity. The comparison class “edge-derived orthogonal dual 3-cell words on one closed curved complex” stays unresolved. An algebraic control that places the second rotation at `T^{-1} U^{-1} T` does multiply to the identity. On that control, omitting the second transport and reversing the second orientation each leave a non-identity product. The rational boost with diagonal `5/4` and off-diagonal `3/4` is refused with `NON_ORTHOGONAL_FACTOR`. The Freudenthal scalar derivative still prints `sqrt(3)/2 + 1`, and that printed value equals `1 + sqrt(3)/2`. The scalar counterexample function is unchanged.

The S4b detector transport is a Lorentzian normal-plane rotation and stays outside this checker. `TFQ-1137` stays `OPEN`. AuthorityEffect: None.

Parent revision `c61c0ecac22947e1feecb4d562ad19eec405d29c`. Executable check from `experiments/general_relativity`: `py -3.12 -m pytest code/tests/test_dual_cell_word.py` (2 passed). Source inspection: `ordered_dual_cell_bianchi_word` multiplies the supplied orthogonal factors as `∏_h T_h U_h^{σ_h} T_h^{-1}`. [Word](src/gr_l1/domain/regge/dual_cell_word.py) · [Test](code/tests/test_dual_cell_word.py)

## Sources and replay

- Source integration provenance: read-only source revision `27f89173efe4a2d98ce0ec48a618f0800595de30` / integration base `origin/main` `a32f21cbe0aaa85cac3c776878ae75093d5aef25`, documented in [SOURCE_TRIAGE_2026-11-28.md](SOURCE_TRIAGE_2026-11-28.md).
- M4 Python domain, coupling, and test modules: [nonabelian_dfm.py](src/gr_l1/domain/cochain/nonabelian_dfm.py), [horizon_report_fibre.py](src/gr_l1/domain/presheaf/horizon_report_fibre.py), [presheaf_lp_coupling.py](src/gr_l1/application/pipelines/presheaf_lp_coupling.py), and [test_dfm_horizon_lggr_coupling.py](code/tests/test_dfm_horizon_lggr_coupling.py).
- Upstream DFM, black-hole report-fibre, and holonomy controls: [ravera_dfm_dossier.md](../../dag/derivations/24_dressing_field/ravera_dfm_dossier.md), [der_12800_report_fibre.md](../../dag/derivations/12_black_holes/der_12800_report_fibre.md), [der_12801_happy_mincut.md](../../dag/derivations/12_black_holes/der_12801_happy_mincut.md), [nonabelian_dfm_control.py](../../atlas/archive/quantum_like_files/code/nonabelian_dfm_control.py), and [holonomy_bridge_control.py](../../atlas/archive/quantum_like_files/code/holonomy_bridge_control.py).

- The [atlas map](../../atlas/reconstruction_map.html) and [reconstruction wall](../../atlas/reconstruction_wall.svg) locate the primitive. The [C2 report](../../dag/derivations/08_spine/unnamed_structure/record/C2/REPORT.md) gives the precise partner, orientation, and selection statements and their Lean dependencies.
- The [marked tree-gauge derivation](../../dag/derivations/06_wdp/der_64_wdp_marked_gauge_transport_and_tree_defect_invariance.md) and [DER-16442 triangle check](../../dag/derivations/integration/next_50_easy/results.md) record the return invariants.
- The [4D hinge drawing](../../education/000_eschaton/minimal_symbol_systems/_images/mss_21_discrete_4d_regge_curvature.svg) accompanies the [Regge lesson](../../education/000_eschaton/minimal_symbol_systems/levels/level_21_discrete_4d_regge_curvature.md). The DAG records [TFQ-1212](../../dag/derivations/26_fsp/tfq_1212_fsp_regge_deficit_action.md) as an imported assumption. [DER-12700](../../dag/derivations/03_finite_obstruction/gravity/der_12700_box_regge_action.md) derives a distinct action result for box cells.
- The Python implementation of the five-rung walk lives in [src/gr_l1/domain/regge/walk.py](src/gr_l1/domain/regge/walk.py) with tests in [code/tests/test_regge_walk.py](code/tests/test_regge_walk.py), configured via [pyproject.toml](pyproject.toml). The [GR-002 manuscript](constraint_closure_and_the_l1structure_of_physical_law.md) retains the broader $\ell^1$ constraint-closure paper and [src/gr_l1/domain/solvers/](src/gr_l1/domain/solvers/) houses the exact LP and obstruction solvers.
- The [Rust computations and finite controls](../../code/rust/sciences/physics/quantum_physics/gravity/regge_walk.rs) and the [runnable example](../../code/rust/sciences/physics/quantum_physics/entrypoints/regge_walk.rs) use the existing primitive-difference, holonomy, angular-momentum, and Regge libraries.
- The [metric-return calculation](../../code/rust/sciences/physics/quantum_physics/gravity/regge_walk/metric_return.rs) uses the [Anomalon interval solver](../../code/rust/sciences/physics/relativity/general_relativity/certified_dihedral.rs) and its [metric transport solver](../../code/rust/sciences/physics/relativity/general_relativity/metric_hinge_transport.rs). The 48 files in the copied source tree come from `anomalon/omega_engine/crates_rs/omega_general_relativity/src` at revision `f5c0b4c52e1c809aa97f8998efbc88df8fbebab2`. The local Cargo target compiles the two hinge modules directly from those files against Omega Codex arithmetic. The source copy retains the line endings of the Anomalon checkout.
