# DER-12700 · A Regge action on box cells and its exact finite Euler–Lagrange step

Milestone 7, item 3 of [the ten milestone plan](../../08_spine/milestones/top_ten_milestones.md).

## Statement

In fm/lean/Sciences/Physics/Relativity/BoxReggeAction.lean (new core-only derivation; no imports; axioms within propext and Quot.sound; integers only; a structural statement on a declared finite variational problem, no physical reading). Terms declared before anything is varied: the complex is a finite list of hinges (edges of a three-dimensional complex of box cells), each with the number of cells around it and the zone whose length it carries; every cell is a rectangular box, so the four parallel edges of a cell carry one length and lengths live on zones; a geometry is a map from zones to integer lengths, nondegenerate when every length is positive; the hinge deficit in quarter turns is 4 minus the number of cells (that each box contributes one quarter turn at each edge whatever its sides is the box-angle term, OWE-10700; the integer part is checked: the two face normals at each edge direction of a box are coordinate axes independent of the sides with dot product zero, box_normals_orthogonal); the hinge measure is the edge length; the action is the sum over hinges of deficit times length; a variation adds integers to the lengths and zones marked fixed are boundary data. (1) The step is exact: action(L + delta) = action(L) + action(delta), with no second-order remainder and no Schlafli term, because no deficit reads a length (action_add). Moving one zone by e changes the action by exactly e times the zone total, the sum of the deficits in that zone (first_variation), and the action regroups by zone (action_regroup). (2) The finite Euler-Lagrange equation: the action is stationary under every variation that keeps the boundary zones fixed exactly when every free zone has zone total zero (stationary_iff); one equation per free zone, not one per hinge. (3) When every hinge has four cells the action is zero for every geometry and stationary for every boundary choice: the equation fixes no length (flat_action_zero, flat_stationary). (4) On a declared hinge table with deficits +1 and -1 in one zone (a table only; realisation by a closed box complex is not claimed) the action is stationary while no hinge is flat (per_zone_weaker): under box variations stationarity is weaker than flatness at every hinge. (5) Fixture, the boundary of the four-cube, generated from its 8 cubical facets: 32 hinges, each in 3 facets, zones taken by axis (the box condition holds by construction; Rust computes the zones from the cells and finds the same four), zone totals 8 each; the action is 8 (L0 + L1 + L2 + L3), positive on every nondegenerate geometry; shrinking a zone by 1 lowers it by 8; no geometry is stationary while any zone is free (tess_cells, tess_zone_totals, tess_action, tess_action_positive, tess_shrinks, tess_no_stationary_geometry). Rust builds complexes from their cells and computes the zones by union of parallel edges in each cell: on the four-cube boundary it reproduces 32 hinges, 4 zones, totals 8; on the cubical three-torus of n^3 cubes (n = 3, 4, 5) every hinge has 4 cells, there are 3n slab zones, the action is 0 and every geometry is stationary; on an open n x n x n block (n = 1..5) every slab zone meets the surface with total 8n + 4, so without a boundary term the equation is not met; the exact step and the first variation hold on 200 sampled integer geometries and moves. Eleven statement mutations fail to compile. Not claimed: the Einstein equations; a simplicial Regge step with angles that depend on lengths, which needs the Schlafli identity and a host for angles (OWE-10701); a boundary term (OWE-10701); a continuum limit, units, coupling to matter, or dynamical lengths in any physical sense (IMG-08, OWE-46).

## Terms declared before the variation

| What the plan asks to declare | Here |
| --- | --- |
| Triangulation | A complex of **box cells**, not a triangulation. Hinges are the edges, with the number of cells around each. |
| Nondegenerate geometry | Every zone length is a positive integer (`Nondegenerate`). |
| Coefficient host | Integers; no reals, floats or square roots. |
| Hinge measures | Edge length, carried by the edge's zone. |
| Deficit | `4 − cells` quarter turns; one quarter turn per box cell is the term `box_angle_terms` (OWE-10700). |
| Variation | Integer moves of zone lengths. |
| Boundary data | Zones marked `fixed` are not moved. |

## Axiom dependencies

From the receipt `dag/derivations/03_finite_obstruction/gravity/evidence/box_regge_action_lean.json`, toolchain leanprover/lean4:v4.33.0: 23 theorems; `box_normals_orthogonal` uses no axioms, the rest use at most `propext` and `Quot.sound`.

## Finite check

`code/rust/checks/checks_g02/box_regge_action.rs` builds complexes from their cells, counts the cells around each edge and computes zones by joining the parallel edges of each cell. `code/rust/checks/checks_g02/tests/test_box_regge_action.rs` checks the four-cube boundary against the Lean fixture (32 hinges, 4 zones, totals 8), the cubical three-torus for n = 3, 4, 5 (all hinges flat, 3n slab zones, action 0), the open block for n = 1..5 (every zone total 8n + 4), the exact step and first variation on 200 sampled integer geometries and moves, the per-zone table, and that dropping one facet of the four-cube boundary is detected. `code/rust/checks/checks_g09/tests/test_box_regge_action_mutations.rs` holds 11 statement mutations that must fail to compile (run with `OMEGA_TEST_LEAN_MUTATIONS=1`).

## What this is and is not

Derived, on the declared terms: for a Regge action whose deficits do not read the lengths, the finite step is exact and the Euler–Lagrange equation is one linear equation per free zone. A flat complex fixes no length; the closed four-cube boundary, a cubical model of a three-sphere, has no stationary geometry at all, since every zone total is 8 and shrinking always lowers the action.

Assumed: the box-angle term (OWE-10700). Supplied, not derived: that cells are boxes and that zones are the lengths.

Not done: angles that depend on lengths (a triangulation), which needs the Schläfli identity and a host for angles; a boundary term that would make the open block stationary (both OWE-10701). Nothing here is the Einstein equations, a continuum limit, units or coupling to matter (IMG-08, OWE-46). The box step is the degenerate case of Regge calculus in which the Schläfli term vanishes because the angles are frozen; the content it carries is the bookkeeping of the variation, not a dynamics of curvature.

## OWE-10700 · Box-angle term

OWED: DER-12700 takes as a term that the angle around an edge of a complex of box cells is counted in quarter turns, one per cell, so that the deficit is 4 minus the number of cells and does not depend on the lengths. Checked in DER-12700: the two face normals at each edge direction of a box are coordinate axes that do not read the side lengths and have integer dot product zero (box_normals_orthogonal). Owed: compute the quarter turn rather than read it from orthogonality, for example by carrying a frame around the edge through the cells with the fold rule of DER-11301 (itself booked against OWE-9300) one dimension up, and show that four cells bring it back unturned.

## OWE-10701 · Simplicial Regge step and a boundary term

OWED: DER-12700 varies a Regge action whose deficits do not read the lengths (box cells), so its step is exact and has no Schlafli term. Owed, as two separate items: (a) on a declared triangulation with lengths that satisfy the triangle and simplex inequalities, the first variation of the sum of hinge deficits times hinge sizes equals the sum of deficits times the variations of the hinge sizes (the Schlafli identity), over a declared host for angles, which the integer core does not supply; (b) a boundary term for complexes with boundary such that fixing the boundary lengths makes the open block of DER-12700, whose slab zones meet the surface with total 8n + 4, a stationary point. Neither is a claim about the Einstein equations; physical readings stay with IMG-08.
