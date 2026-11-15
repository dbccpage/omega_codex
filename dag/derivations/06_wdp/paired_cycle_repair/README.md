# Real polarization as a difference of paired-cycle minima

DER-9137 proves simultaneous attainment of the local repair minima
for cycles sharing one root. DER-9139 gives their weighted signed
circulations. DER-9203 recovers a real pairing by squaring the
separate minima before summing. Here each squared contribution is
itself an attained minimum of a cycle built from source edges.

For each ordered pair of edges, with one edge from each source cycle,
put their claim product on an edge of a new directed cycle. Enumerate
the pairs in source order. Give every new edge the product of the
two lightest source prices. The new circulation is the product of
the original circulations by distributivity. This also multiplies
the weighted signed circulations and the minimum repair costs.

Supply a matching between the two indexed families and construct one
paired cycle per matched sector. Join the paired cycles only at their
root. The task is to repair the paired claims to a coboundary, over
all integer vertex potentials, with the new weighted L1 residual.
The attained joint minimum is the sum of the products of matched
source minima. Matching each sector with itself gives exactly the
DER-9203 quadratic capacity. The polarization uses the self-matched
minima of the sum and difference stages. Their signed difference is
four times the real dot product of the scaled signed circulations.

The product construction and the sector matching are supplied. In the
two-sector fixture the source charges are (2,0) on each side. Matching
equal indices gives minimum 4, and exchanging the right indices gives
minimum 0. Both sides retain the same local minima up to the exchange.
The construction gives a repair interpretation of the finite real
lift. Earlier Codex structure still has to account for choosing this
composition and matching, and IMG-03 still owes coherent complex
phase. The target comparison is the conditional lift in TFQM at
`e45ed2e133920aa3790af8c5e072ee9829898490`, stage `08_l1_to_l2`.

## Checks

```powershell
lake build WitnessedDifference.PairedCycleRepair
cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_paired_cycle_repair
```

Pinned Lean checks seven statements with `propext` and `Quot.sound`.
The checker rejects an incorrect matched minimum in the fixture.
Rust directly enumerates normalized potentials for 81 pairs of
weighted two-edge sources and their four-edge product cycles, and
separately checks both matchings in the fixture.