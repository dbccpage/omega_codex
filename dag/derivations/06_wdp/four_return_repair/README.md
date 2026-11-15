# Four-position return and the pairing from repair minima

DER-9144 realizes the real quadratic capacity and its polarization
through attained paired-cycle minima. DER-62 supplies Gaussian
integers and a two-point Parseval identity. DER-84 gives the
parallelogram law for capacities. DER-174 and DER-175 classify finite
characters and prove their orthogonality under scalar hypotheses.
This slice computes the four-position transform directly in the
repair calculus. It is a finite step toward the conditional Hilbert
lift in TFQM at `e45ed2e133920aa3790af8c5e072ee9829898490`,
stage `08_l1_to_l2`.

Supply four integer stagings a,b,c,d for the same sectors and the
cyclic turn (a,b,c,d) ↦ (d,a,b,c). Form the total a+b+c+d,
the alternating staging a−b+c−d, and the two opposite-position
differences x=a−c and y=b−d. A turn acts on the differences as
(x,y) ↦ (−y,x). With the sector base-charge weights this is
multiplication by i on the corresponding Gaussian-integer charge
vector. The differences both vanish exactly when two turns already
fix the row. The row (1,0,−1,0) has a nonzero difference and turns
to (0,2) in the two difference coordinates.

Four times the sum of the four staging capacities equals the
capacity of the total plus the capacity of the alternating staging
plus twice the sum of the two difference capacities. This follows
from three applications of the parallelogram law. It applies to
the attained paired-cycle minima, with no scalar division.

Use the polarization of those minima for the four combinations of
the two difference coordinates from each of two rows. Adding the
two like-coordinate polarizations gives the real component.
Subtracting the crossed polarizations gives the imaginary component.
Together they equal four times the standard conjugate dot product
of the Gaussian-integer charge vectors.

Reversing the order while fixing the first and third positions
preserves the difference capacity and conjugates the pairing. The
return positions, coherent cycle order, and common identification
of the repair sectors across positions are inputs. The construction
does not derive a period-four witness from the one-place model or
select its direction. Promotion to a normalized general Hilbert
lift remains open under IMG-03.

## Checks

```powershell
lake build WitnessedDifference.FourReturnRepair
cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_four_return_repair
```

Pinned Lean checks eleven statements. Four-turn cancellation has no
axiom dependencies, the nonzero fixture uses `propext`, and the
other nine also use `Quot.sound`. Lean rejects an incorrect halfway
readout in the nonzero fixture. The two Rust checks cover all 81
ternary rows, with exactly nine fixed under a half turn, and both
pairing directions using minima of two-edge concentrated-claim
fixtures.