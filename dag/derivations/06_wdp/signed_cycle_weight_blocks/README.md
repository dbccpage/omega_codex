# Signed rational blocks from cycle circulations

This derivation adapts the Atlas artifact
`noncollapse_hilbert_boundary/research/noncollapse/SignedStockLift.lean`
from Omega checkout `be7d021716511de1785194d44d0d23e7f1fc7c21`,
SHA-256 `7e14bb590da9e98f8ea7d0227a3ea69c1d0eef1f52449bcd0cf90b7878609943`.
It uses the registered arithmetic in DER-9136 and the weighted cycle
model in DER-9137 in place of the archive's guarded four-cycle stock.
TFQM comparisons are TFQ-0295 and TFQ-0252 at
`e45ed2e133920aa3790af8c5e072ee9829898490`. DER-263 separately
registers coordinatewise phase-blind descent obstructions.

In each supplied oriented cycle let `c` be the circulation multiplied
by the lightest edge price. Its magnitude is the DER-9137 minimum
repair cost. Applying a shared stock potential leaves the signed list
of these weighted circulations invariant. When the total `N` of the
magnitudes is positive, put `|c|N` copies of `sign(c)/N` in the block
for charge `c`. This uses the DER-9136 blocks and negates coordinates
in the negative blocks. Reversing a charge negates its block and
preserves its squared mass.

Summing a block recovers its weighted signed circulation. Squaring
and summing gives `|c|/N`; the full list has `N²` coordinates and
square mass one. Equality of the full positive-total lift records
is exactly equality of the ordered weighted circulation lists.
At zero total there is no normalized block list.

For two given unit-price cycles, the charge lists (1,1) and (1,−1)
give equal squared block weights. Applying the same specified
3-4-5 rotation to the aligned coordinate pairs gives (49/50, 1/50)
and (1/50, 49/50). The rotation preserves the squared sum of every
rational pair. This supplies a finite test that uses the recovered
real sign. The chosen orientation, sector prices, alignment, and
rotation are inputs. Selection of the sectors and prices, physical
availability of the operation, and coherent complex phase remain open.

## Checks

```powershell
lake build WitnessedDifference.SignedCycleWeightBlocks
cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_signed_cycle_weight_blocks
```

Pinned Lean checks ten statements using `propext` and `Quot.sound`.
Rust checks all 2,187 ternary claim lists on two weighted cycles,
including 2,054 positive and 133 zero-total cases, and both exact
mixed outputs.
