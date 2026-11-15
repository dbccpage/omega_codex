# Which phase comparisons determine the cross term

This derivation starts from the two blocks of DER-9200 and the
Gaussian-rational arithmetic of TFQ-0617. Its source comparison is
TFQ-0305 and Theorem 6 part 1 of
`dag/derivations/08_l1_to_l2/sources/qm_020_born_normalization_and_conditional_hilbert_lift.md`
in TFQM at `e45ed2e133920aa3790af8c5e072ee9829898490`. DER-173 decodes a
relative phase from readouts of an amplitude pair with a fixed mixing
law. Here the amplitudes are fixed at the probes and the unknown is an
entry of the pairing. DER-263 independently computes the result of
averaging conjugations by a supplied phase list.

Supply a Hermitian two-coordinate form over Gaussian rationals with
real diagonal entries a and b and off-diagonal entries c and conj(c).
Its diagonal value at (x,y) is
a|x|² + b|y|² + 2 Re(conj(x) c y).
Every choice of c gives the same separate axis readouts. Multiplying
both coordinates by i preserves the value for every c.

Compare the joint readouts with x=1 and y=1 versus −1, then with x=1
and y=i versus −i. The differences, with the second subtraction
reversed, are 4 Re(c) and 4 Im(c). Both comparisons have equal
readouts exactly when c=0. Each equality alone admits a nonzero
coupling. Invariance under multiplying only the second coordinate
by i implies both equalities by applying the turn twice. When c=0,
that turn preserves the readout for every x and y.

At a=b=2, the nonzero coupling c=1 gives the sum of squares
|x|²+|y|²+|x+y|². At (1,1) the coupled and diagonal forms give 6
and 4. To test the DER-9200 masses, use the blocks
((1+i)/3, 1/3) and ((2+i)/3, 1/3), and sum the two aligned
coordinate-pair readouts at a=b=1. The diagonal choice c=0 gives 1.
The coupled choice c=1/2 gives 13/9, then 10/9 after multiplying only
the second block by i. This coupled readout is half the sum of squares
above in each aligned pair. Both choices give the same readouts when
the sectors are presented separately.

The normalization of the separate readouts and the common quarter turn
therefore allow multiple joint readouts even inside the supplied
Hermitian class. The relative turn is an exact selection criterion
within the two-coordinate class. The source of the Hermitian ansatz,
the availability of independent turns, and any proof that a joint cost
must be invariant under them remain open under IMG-03.

## Checks

```powershell
lake build WitnessedDifference.RelativePhasePairing
cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_relative_phase_pairing
```

Pinned Lean checks eight statements with `propext` and `Quot.sound`.
Lean rejects a deliberately changed joint readout. Rust checks the
normalization fixture by an independent sum of squared norms and
checks both comparisons for 625 Gaussian-integer couplings.
