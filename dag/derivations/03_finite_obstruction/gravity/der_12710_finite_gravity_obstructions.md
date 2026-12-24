# Finite Box-Regge Separations from Discrete Einstein Equations (`DER-12710`)

## Source and Scope

- Lean module: `fm/lean/Math/WitnessedDifference/FiniteGravityObstructions.lean` (`WitnessedDifference.FiniteGravityObstructions`, receipt `dag/derivations/03_finite_obstruction/gravity/evidence/finite_gravity_obstructions_lean.json`).
- Rust kernel and check: `code/rust/math/information_theory/information/finite_gravity_obstructions.rs`, `code/rust/checks/checks_g07/tests/test_relativity_m6_m7.rs`.

## Exact Accounting of What Box Regge Action Lacks for Discrete Einstein Equations

In `DER-12700` (`WitnessedDifference.BoxReggeAction`), every cell is an orthogonal box whose dihedral angles are fixed quarter turns independent of the side lengths `L`. As formalized in `FiniteGravityObstructions`:
1. **Zero local metric stiffness (`sourced_stationary_iff`, `sourced_geometry_dichotomy`)**: Coupling a zone stress source `J` yields the one-equation-per-free-zone law `zoneTotal hs z = J z`. Because `zoneTotal hs z` depends only on combinatorial hinge multiplicities and never reads `L`, either `zoneTotal hs z != J z` on some free zone (no length assignment `L` is stationary) or `zoneTotal hs z = J z` on all free zones (every length assignment `L`, flat or stretched, has identical zero variation). A finite Einstein-equation analogue requires length-dependent dihedral angles together with a simplicial Schlafli identity (`OWE-10701` part a, still open) and continuum refinement (`OWE-10706`, `IMG-08`, still open).
2. **Scale invariance fixes no gravitational unit (`action_unit_rescaling`, `stationary_unit_invariant`)**: Rescaling all zone lengths by any positive integer `s` scales the action by `s` and leaves `Stationary` unchanged, giving a decisive negative on `OWE-10704` (no length unit, Newton constant, Planck length, or Barbero-Immirzi parameter is fixed by the finite chain).

## Five Checked Results in `FiniteGravityObstructions`

1. **Four-dimensional box-frame fold transport (`OWE-10700` on `OWE-9300`)**: On `Int^4`, `foldTurn4` preserves integer dot products, cancels on reversal (`foldTurn4_reverse_cancel`), composes to the identity around four orthogonal box cells (`four_cells_around_hinge_identity`), and leaves an order-four quarter turn around three cells (`three_cells_leave_quarter_turn`).
2. **Open-block Gibbons-Hawking-York boundary counterterm (`OWE-10701` part b)**: Each slab zone of an open `n x n x n` block has bulk `zoneTotal = 8 n + 4` (`openSlab_bulk_zoneTotal`); adding `-2` quarter turns per two-cell flat-boundary hinge and `-3` per one-cell ridge hinge contributes `-(8 n + 4)` (`openSlab_ghy_counterterm`) and makes every slab zone stationary (`openBlock_ghy_stationary`). `OWE-10701` part a (length-dependent Schlafli identity) stays open.
3. **Unit-selection negative (`OWE-10704`, discharged)**: `action_unit_rescaling` and `stationary_unit_invariant`.
4. **Sourced zone law and metric-stiffness dichotomy (`OWE-10705`, discharged)**: `sourced_stationary_iff` and `sourced_geometry_dichotomy`.
5. **Multi-step closed-loop transport readout (`OWE-10708`, discharged on `OWE-10707`)**: Composing permutations along a `K`-step closed path of bilinear step costs is invariant under onsite potentials (`multi_step_onsite_invariant`), conjugates by basepoint relabelling under slice gauge changes (`closed_loop_conjugacy`), and separates round-trips from multi-step holonomy on `Z/5` (`z5_two_step_loop_separation`).

## Claim Hygiene Summary

1. **What it supports**: Discharge of `OWE-10704`, `OWE-10705`, and `OWE-10708` (on `OWE-10707`), resolution of `OWE-10701` part b (boundary counterterm), 4D fold-transport verification on `OWE-9300` toward `OWE-10700`, and an exact metric-stiffness separation between fixed-angle box Regge and discrete Einstein equations.
2. **What it does not support**: Length-dependent simplicial Schlafli (`OWE-10701` part a), continuum refinement (`OWE-10706`), or continuum/simplicial Einstein dynamics (`IMG-08`).
3. **Narrowest defensible claim**: All 26 theorems in `WitnessedDifference.FiniteGravityObstructions` check in Lean 4.33 core within `{propext, Quot.sound}`, and `test_relativity_m6_m7` checks the 4D fold transport, `n x n x n` GHY counterterm, unit scaling, sourced zone dichotomy, and `Z/5` multi-step loop conjugacy.
4. **Next test needed**: Formulate rational Cayley-Menger area variations around a flat 4-simplex to test `OWE-10701` part a.
