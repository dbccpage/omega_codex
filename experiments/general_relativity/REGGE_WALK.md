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

## Sources and replay

- The [atlas map](../../atlas/reconstruction_map.html) and [reconstruction wall](../../atlas/reconstruction_wall.svg) locate the primitive. The [C2 report](../../dag/derivations/08_spine/unnamed_structure/record/C2/REPORT.md) gives the precise partner, orientation, and selection statements and their Lean dependencies.
- The [marked tree-gauge derivation](../../dag/derivations/06_wdp/der_64_wdp_marked_gauge_transport_and_tree_defect_invariance.md) and [DER-16442 triangle check](../../dag/derivations/integration/next_50_easy/results.md) record the return invariants.
- The [4D hinge drawing](../../education/3_minimal_symbol_systems/_images/mss_21_discrete_4d_regge_curvature.svg) accompanies the [Regge lesson](../../education/3_minimal_symbol_systems/levels/level_21_discrete_4d_regge_curvature.md). The DAG records [TFQ-1212](../../dag/derivations/26_fsp/tfq_1212_fsp_regge_deficit_action.md) as an imported assumption. [DER-12700](../../dag/derivations/03_finite_obstruction/gravity/der_12700_box_regge_action.md) derives a distinct action result for box cells.
- The Python implementation of the five-rung walk lives in [src/gr_l1/domain/regge/walk.py](src/gr_l1/domain/regge/walk.py) with tests in [code/tests/test_regge_walk.py](code/tests/test_regge_walk.py), configured via [pyproject.toml](pyproject.toml). The [GR-002 manuscript](constraint_closure_and_the_l1structure_of_physical_law.md) retains the broader $\ell^1$ constraint-closure paper and [src/gr_l1/domain/solvers/](src/gr_l1/domain/solvers/) houses the exact LP and obstruction solvers.
- The [Rust computations and finite controls](../../code/rust/sciences/physics/quantum_physics/gravity/regge_walk.rs) and the [runnable example](../../code/rust/sciences/physics/quantum_physics/entrypoints/regge_walk.rs) use the existing primitive-difference, holonomy, angular-momentum, and Regge libraries.
- The [metric-return calculation](../../code/rust/sciences/physics/quantum_physics/gravity/regge_walk/metric_return.rs) uses the [Anomalon interval solver](../../code/rust/sciences/physics/relativity/general_relativity/certified_dihedral.rs) and its [metric transport solver](../../code/rust/sciences/physics/relativity/general_relativity/metric_hinge_transport.rs). The 48 files in the copied source tree come from `anomalon/omega_engine/crates_rs/omega_general_relativity/src` at revision `f5c0b4c52e1c809aa97f8998efbc88df8fbebab2`. The local Cargo target compiles the two hinge modules directly from those files against Omega Codex arithmetic. The source copy retains the line endings of the Anomalon checkout.
