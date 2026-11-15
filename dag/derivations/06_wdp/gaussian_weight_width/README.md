# Exact Gaussian-rational width for two normalized weights

DER-9136 supplies rational square-mass blocks. TFQ-0617 supplies the
Gaussian-rational carrier and its square norm. The TFQM comparisons
are TFQ-0292 and TFQ-0295 at revision
`e45ed2e133920aa3790af8c5e072ee9829898490`. TFQ-0292 considers
extending the scalar field to supply the necessary square roots. Here
the field stays fixed and the width of each sector can vary.

Pair adjacent real rational coordinates as the real and imaginary
parts of a Gaussian-rational coordinate, padding an odd last
coordinate with zero. This preserves the sum of squared norms and
uses ⌈n/2⌉ coordinates for a list of length n, including the DER-9136
blocks.

The task is to realize squared masses 1/3 and 2/3 in two specified
sectors at unit total mass. The comparison class is every pair of
finite Gaussian-rational coordinate lists. The cost is the sum of
their lengths. Clearing denominators in a single-coordinate
representation of k/3 gives 3(a²+b²)=k d² for k=1 or k=2 and d>0.
Modulo 3 first forces 3 to divide d and then forces it to divide a
and b. Dividing all three by 3 yields a smaller positive
denominator. Thus both sectors require at least two coordinates.
The lists ((1+i)/3, 1/3) and ((2+i)/3, 1/3) attain the exact minimum
of four coordinates in total.

The two-coordinate vector (1, 1+i) gives squared masses in ratio 1:2.
A common Gaussian-rational scalar that made the total one would have
squared norm 1/3, which the same obstruction excludes. The width
bound uses fixed unit normalization.

Multiplication by the supplied i preserves each sector's mass, and
applying it twice negates the list. Sector selection, the availability
of coherent phase operations, and the general inner-product bridge
remain open under IMG-03.

## Checks

```powershell
lake build WitnessedDifference.GaussianWeightWidth
cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_gaussian_weight_width
```

Pinned Lean checks nine statements using `propext` and `Quot.sound`.
The checker rejects a changed witness for the second sector. Rust
checks 167,445 integer triples against both single-coordinate
equations, the exact witness and quarter turns, and packing lengths
zero through fifteen. Fable reviewed the distinction between
representing the ratio and normalizing the vector to unit mass.