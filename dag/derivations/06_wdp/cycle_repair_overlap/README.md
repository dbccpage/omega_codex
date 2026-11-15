# Overlap test for attaining weighted cycle minima

DER-9137 identifies the roots of supplied cycles and gives each
remaining vertex a separate tag. This derivation permits any
supplied identifications of local vertices, retaining one common
root. It uses the strictly lightest-edge uniqueness theorem of
DER-114 at Omega checkout `e0783debb165836e5783b1e567ae046e5075ca70`
and the `Sector`, `weight`, and `localCost` definitions of DER-9137.
The downstream comparison is TFQ-0295 at
`e45ed2e133920aa3790af8c5e072ee9829898490`.

The task is simultaneous minimization of the supplied cycle repair
costs. The comparison class is every integer potential on the chart's
global vertices, with each cost read on that cycle's local vertices.
The cost is the sum of edge price times absolute residual. The
separate minimum on each cycle is the price of its lightest edge
times absolute circulation.

With a strictly lightest edge in each cycle, every minimizing local
potential differs from the constructed one by a constant on its
vertices. Subtracting the shared root value fixes all of those
constants. A joint attainer therefore exists exactly when the
root-normalized values agree wherever the chart identifies local
vertices. The Boolean checker decides this finite agreement test.
On agreement, assembling the table gives an attaining potential.
This direction and the Boolean agreement test also work with ties.
With strict prices, disagreement forces every joint cost to exceed
the sum of the separate minima by at least one integer cost unit.

The chart, prices, and claims are supplied. A tied-price control
shows how distinct chosen minimizing potentials can disagree while
another choice attains the joint minimum. The result gives a
criterion for reusing the separate minima in DER-9136. It does not
select the charts or prices or close OWE-09 or IMG-03.

## Checks

```powershell
lake build WitnessedDifference.CycleRepairOverlap
cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_cycle_repair_overlap
```

Pinned Lean checks six statements using `propext` and `Quot.sound`.
Rust compares the agreement test to direct joint-cost search on
all 2,187 ternary claim lists for a triangle and square sharing two
vertices. The root is fixed at zero and each of four other vertices
ranges from −3 to 3. A second Rust test checks the tied-price control.
