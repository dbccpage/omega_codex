# Rational blocks for a finite list of weights

This slice extracts the normalization calculation from the Atlas archive
`noncollapse_hilbert_boundary/research/noncollapse/RepairAmplitude.lean`
(SHA-256 `8d9f0faf7a2a5bdd9492be9544ee8e3f4d4d18bd60e736c1372848ecc0fc2b2b`) at the preserved source checkout `be7d021716511de1785194d44d0d23e7f1fc7c21`.
The TFQM comparison is TFQ-0290 and TFQ-0295 at
`e45ed2e133920aa3790af8c5e072ee9829898490`. TFQ-0290 normalizes supplied
weights. TFQ-0295 compares this with the squared readout of a supplied
lift. This derivation constructs a lift on a refined rational carrier.

Given a finite ordered list of natural weights with total N > 0,
weight m gets mN copies of 1/N in its own block. The squared block
mass is m/N. A zero-weight block is empty. The concatenated list
has length N² and squared mass one.

The only imported mathematical host is the existing constructive
rational quotient and its arithmetic in DER-9124. The weights, their
ordering, and the positive total are inputs. OWE-09 still tracks
selection of weights from repair orbits. The scalar-action,
capacity and phase requirements for IMG-03 remain open. The
normalized weights here have no probability interpretation assigned.

## Checks

```powershell
lake build WitnessedDifference.ConstructiveRationalHost
lake build WitnessedDifference.RationalWeightBlocks
cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_rational_weight_blocks
```

The independent Rust enumeration checks the explicit blocks over all
1,295 positive weight lists in {0,1,2,3,4,5}⁴ and both zero-total
boundaries, the empty list and the all-zero list. It compares exact
integer numerators by cross multiplication.
