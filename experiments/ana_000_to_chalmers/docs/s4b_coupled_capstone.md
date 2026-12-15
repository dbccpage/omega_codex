# S4b fixed-boundary Regge and matter pilot

This slice follows the S4b question in the merged capstone contract and uses the incidence and interval convention of `DER-16579`. It starts from `uniform false true` at `9ed57db3acc7dc93ddfd93373fc0479b26eef798`. The 24 pentachora have 48 boundary tetrahedra, 64 boundary edges, and one interior edge `lo a`–`hi b`. Every vertex is on the boundary. The two cases vary only that edge's squared interval from `−3` by `1/10` and `1/5`. The old hinge orthogonality equation is `gram2 h u = offset` for a rim ray `u`, so the old `starB` allows only offset zero on this fixed boundary. [Capstone contract](capstone_contract.md) · [Original Lean geometry](../../../lean4/WitnessedDifference/JointLorentzianCausalSpinor.lean)

## Geometry, action and detector

The oriented cyclic link of the timelike hinge `(lo a, lo b, hi b)` meets six cells. In the doubled Gram convention, the hinge determinant is `−16 − offset²`. Projecting the rim rays orthogonally onto the normal plane adds `2 offset² / (16 + offset²)` to each rim Gram entry. The executable derives the invariant from each cell's edge table and checks this formula. For an acute sector with cosine `c`, take the Weierstrass slope `sin θ / (1 + c)` when rational. The two fixtures require algebraic factors. The chosen short-arc lift has positive real part and negative imaginary part, with squared components `(1 + c)/2` and `(1 − c)/2`. Its square is the oriented vector rotation. The ordered product of the six lifts is `z`. [Intrinsic Lorentzian dihedral implementation](../../../atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/src/gr_l1/domain/regge/lorentzian_regge.py) · [Prototype](../code/python/s4b_coupled_capstone.py)

Use the real signed Regge action on the regular branch, summing `A ε` over interior hinges and `A ψ` over exterior angles on the boundary. Timelike interior terms use `2π − ∑ θ`, with `π − ∑ θ` for the corresponding exterior angle. The spacelike terms use the negative of the signed rapidity sum, with zero real reference rapidity for the boundary term. The replay checks nonzero Gram determinants for triangles, tetrahedra, and cells in neighbourhoods of the fixtures. It checks the exact Schläfli angle-derivative cancellation over all ten hinges of every cell, including boundary contributions. With boundary areas fixed, the variation reduces to the eight interior areas touching the varied edge. The active spacelike stars have four light-cone crossings.

A charged mode lives on the six-cell cycle, with preparation through a boundary tetrahedron on the first cell. Its Lorentzian action is minus the positive transverse cost `A/2` times the sum of six squared covariant differences and the squared difference at the inlet. This uses the area `A` of the same timelike hinge and the same transport that goes into the detector. In the parallel frame the solution is affine along the unrolled path from `v` to `conj(z) v`; the field at the attached node is `v = 6 B / (6 + d)`, where the inlet amplitude is `B` and `d = 2 − 2 Re(z)`. Substitution gives reduced matter action `−(A/2) |B|² d/(6+d)`. The normalized two-arm detector with input `v` returns `2 + 2 Re(z)`. The opposite sheet changes this to `2 − 2 Re(z)` and removing the interference term gives the constant `2`.

### Flat-reference spin terms

At zero offset the angles with cosines `3/5` and `4/5` add to `π/2`, and the third angle is `π/2`. The six angles therefore sum to `2π`; the sector-wise lift has flat-limit holonomy `−1`. The earlier `stepLift .flat` uses `+1`. Recovering that flat limit along this family requires a different spin/reference term. Changing one bond lift changes the sign of `z` and changes `d` in the matter action as well as the detector. Solving the matter equations again on that sheet puts the balancing inlet intensities between `9978` and `9979` at offset `1/10` and between `2384` and `2385` at offset `1/5`. [Earlier flat lift](../../../lean4/WitnessedDifference/JointLorentzianCausalSpinor.lean) · [Flat-reference control](../code/python/test_s4b_coupled_capstone.py)

## Checked result

Let `g` be the gravity variation and `s` the reduced matter variation per unit inlet intensity. In each case define the exact inlet intensity by `−g/s`. The rational intervals below certify signs and distinguish the two cases. This is an existence and sensitivity test at these two prescribed rational geometries.

| Interior-edge offset | Inlet intensity | Normalized phase readout |
| --- | --- | --- |
| `1/10` | `34.88` to `34.89` | `0.0000013` to `0.0000014` |
| `1/5` | `33.18` to `33.19` | `0.000020` to `0.000021` |

Applying the second inlet to the first edge value leaves a strictly positive edge residual after the interior matter equations are solved. Both fixtures have nonzero sourced curvature in the selected hinge star. Python checks the full finite geometry, angle variation, and mode solution. Rust independently reconstructs the projected sector factors, lift, readout, and matter variation and uses the gravity intervals certified by the Python replay. Lean checks the two signatures and the reduced balance and sensitivity identities. [Shared fixture](../evidence/s4b_fixture.json) · [Lean](../lean4/review/S4bCoupledCapstone.lean) · [Rust replay](../../../code/rust/checks/checks_g07/tests/test_chalmers_s4b_coupled_capstone.rs)

`C¹ ⊕ C⁰` has no role in this chosen action. The existing `S₃` commutator `[s01, s12] = c021` remains a comparison with different transport terms. The `Spin(2)` result is phase-sensitive on the calibrated two-arm comparison. A nonclassical comparison, operational correction and erasure of detector records, and the encounter-law obligation remain open. `REALIZED ON T` for the full capstone still requires the shared G1–G8 receipt. [Nonabelian control](../lean4/ClosedInterferometerRegge.lean)

## Replay

The review receipt binds the executed Python controls, Rust test, and Lean axiom audit to the replay sources and shared fixture at its recorded revision. [Source-bound review receipt](../evidence/s4b_review_receipt.json)

From the repository root, use Lean 4.33.0 and the Python GR package dependencies. The source dependencies for the Lean audit can be built in scoped targets.

```sh
(cd atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/lean4 && lake build GR002.ConformalScaleDescent)
lake build WitnessedDifference.JointLorentzianCausalSpinor
LEAN_PATH=atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/lean4/.lake/build/lib/lean:.lake/build/lib/lean \
  lean experiments/ana_000_to_chalmers/lean4/review/S4bCoupledCapstone.lean
PYTHONPATH=atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/src python \
  experiments/ana_000_to_chalmers/code/python/s4b_coupled_capstone.py
PYTHONPATH=atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/src python -m unittest discover \
  -s experiments/ana_000_to_chalmers/code/python -p 'test_s4b_coupled_capstone.py'
cargo test --offline --locked --manifest-path code/rust/Cargo.toml \
  -p checks_g07 --no-default-features --test test_chalmers_s4b_coupled_capstone
```
