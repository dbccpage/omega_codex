# Finite sector calibration and the repair-cost obstruction

DER-84 gives the parallelogram law for an integer-valued capacity
and recovers the polarized pairing under that law. DER-9137 gives
the jointly attained L1 minimum for weighted cycles sharing one root.
This slice compares them on the same integer staging coordinates.
TFQ-0305 and Theorem 6 part 1 of
`dag/derivations/08_l1_to_l2/sources/qm_020_born_normalization_and_conditional_hilbert_lift.md`,
at TFQM revision `e45ed2e133920aa3790af8c5e072ee9829898490`, provide
the comparison with additive sector weights and the conditional lift.

On any finite list of integer coordinates, let C be an integer-valued
readout and e_i the staging with value one at i and zero elsewhere.
The parallelogram law and invariance under negating any one coordinate
are equivalent to the formula C(u) = Σ_i C(e_i) u_i². For the forward
direction, split off the first coordinate. The sum and difference of
the two pieces differ by just one permitted sign change. The
parallelogram law then gives the sum of the two separate values.
Induction and the integer homogeneity from DER-84 finish the proof.
The polarized value C(u+v) − C(u−v) is four times
Σ_i C(e_i) u_i v_i. Positive axis calibrations give the usual positive
weighted dot product on this integer carrier.

The raw repair cost comparison uses two unit-price two-edge cycles
sharing one vertex. Put a signed charge on the first edge in each
cycle and put zero on the other edge. DER-9137 proves the common
potential computes the minimum among all integer potentials.
The attained minima for (1,0), (0,1), (1,1), (1,−1) are 1, 1, 2, 2.
Squaring those minima gives 8 and 4 on the two sides of the
parallelogram identity. Thus squaring the joint L1 minimum fails to
supply the law even on this restricted shared-root model.

This identifies the real pairing when the law and independent signs
hold. The stages, the axis calibrations, and the laws are supplied
inputs. In particular the raw repair minimum leaves OWE-15 open.
DER-9201 asks a different question about an already Hermitian form.
Here no Hermitian form, scalar field, or complex phase operation is
used. The complex lift remains open under IMG-03.

## Checks

```powershell
lake build WitnessedDifference.SectorCapacity
cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_sector_capacity
```

Pinned Lean checks seven statements with `propext` and `Quot.sound`.
It rejects changing the plus-stage repair minimum from 2 to 3.
Rust independently minimizes the four repair fixtures over the two
leaf potentials in −4 through 4 and checks the weighted identities on
81 pairs of three-coordinate stagings.