# Real pairing from the separate repair minima

DER-9137 computes all local minima at one common attaining potential
for a supplied family of cycles meeting at a single root. DER-9139
identifies each local minimum with the magnitude of its weighted
signed circulation. DER-9202 derives diagonal capacities from the
parallelogram law and relative sign invariance. This slice supplies a
capacity with those properties from the separate minima and checks
what happens when only their sum is retained.

Fix the cycles, their prices and the base claims. For an integer
staging u, multiply all claims in sector i by u_i. If its weighted
signed circulation before scaling was c_i, the attained local minimum
after scaling is |c_i u_i|. Square each local minimum and sum the
squares. The resulting capacity is Σ_i c_i² u_i². Its parallelogram
law and independent sign invariance follow, and its polarization is
four times the real dot product of the signed charge vectors
(c_i u_i) and (c_i v_i). Coordinates with c_i=0 have zero weight.

On the unit-price two-cycle model of DER-9202, let T be the total
minimum. The stages (2,0) and (1,1) both give T=2. Their separate
minima give squared sums 4 and 2. In fact, if an integer capacity
satisfies the parallelogram law and has the form f(T), it must vanish
everywhere on this model. The law at the two axes gives f(2)=2f(1).
Quadratic scaling on one axis gives f(2)=4f(1). Every attained total
can be realized on the first axis, so homogeneity forces all the
remaining values to vanish as well.

This supplies a real quadratic capacity on the fixed, sector-resolved
model. It uses the operation of squaring before aggregation and
the common-potential setting of DER-9137. The comparison with
TFQ-0305 at revision `e45ed2e133920aa3790af8c5e072ee9829898490` is
about the information kept by a lift. The squared-minimum weights
differ from the linear weights of DER-9136. For example, the minima
(1,2) give normalized weights (1/5,4/5) after squaring, compared with
(1/3,2/3) for linear normalization. Deriving which readout earlier
Codex structure selects and adjoining coherent complex phase remain
open under OWE-15 and IMG-03.

## Checks

```powershell
lake build WitnessedDifference.ResolvedRepairCapacity
cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_resolved_repair_capacity
```

Pinned Lean checks five statements. The equal-total fixture uses
`propext` alone and the other four also use `Quot.sound`. Lean rejects
an incorrect attained total for the doubled axis. Rust enumerates
leaf potentials to check both equal-total fixtures and checks the
parallelogram and polarization on 49 pairs of signed stagings.