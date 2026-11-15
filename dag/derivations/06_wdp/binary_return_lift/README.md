# When a lifted binary return has a distinct half turn

DER-02 supplies the two-element operation C2 with the nonidentity
step squaring to identity. DER-9145 supplies the four-position return
and its opposite-position readout. The related Atlas comparison is
`noncollapse_hilbert_boundary/research/noncollapse/BinaryPhaseBoundary.lean`
(SHA-256 `22787c7fb352cb18fad862c7e08823036574c37df06a6268362b30e58286feb9`),
preserved in the Atlas worktree at checkout
`be7d021716511de1785194d44d0d23e7f1fc7c21`. That file forbids a
multiplicative embedding of the binary step as a quarter turn.
Here the obstruction applies to every composition-preserving action
and the products on a supplied two-element extension are classified.

Write each lifted history as a visible C2 entry and a C2 kernel
entry. Supply associativity, preservation of visible multiplication,
and the central kernel law that multiplying by a pure kernel entry
translates the kernel coordinate. These laws determine the entire
multiplication from the square of the lift whose kernel coordinate
is identity. There are exactly two products under these hypotheses.

In the split product every square is identity. In the cyclic product,
either lift of the visible step squares to the nonidentity kernel
element, which itself squares to identity. The two lifts act on the
DER-9145 row by opposite turns and have the same half turn.
Reversal is a product-preserving map over the visible history and it
exchanges the two lifted steps. For a row with nonzero differences,
the half turn changes the readout even though its visible operation
is identity.

A composition-preserving action of the original C2 always sends two
steps to identity. Every action on a one-place carrier has the same
effect for identity and the kernel element, even when the history
extension is cyclic. The classification assumes the lifted carrier,
central kernel translation and visible projection. It gives a
direction-independent condition for the half turn to survive in the
history. The earlier reciprocity laws still have to supply the kernel
and select the cyclic multiplication before this can derive the
return required by IMG-03.

## Checks

```powershell
lake build WitnessedDifference.BinaryReturnLift
cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_binary_return_lift
```

Pinned Lean checks twelve statements. Ten are axiom-free, the row
fixture uses `propext`, and the classification uses `propext` and
`Quot.sound`. Lean rejects a control identifying the cyclic product's
square with identity. Rust enumerates all sixteen product tables
compatible with projection and kernel translation, checks every
associativity triple, and checks the resulting readout under both
turn directions.