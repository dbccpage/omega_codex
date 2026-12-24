# DER-9152 · Cycle overlap and rational repair mass

Source checkout: Omega Codex at cf94669f1d6ac019bd984e549561d08acdf923de.
The construction uses [DER-9137](../cycle_repair_weight_blocks/README.md)
for weighted cycle sectors and simultaneous minima, and extends
[DER-9138](../cycle_repair_overlap/README.md) from canonical-potential
agreement to an exact test in the two-cycle, two-shared-vertex chart.
It carries the weighted signed circulation of
[DER-9139](../signed_cycle_weight_blocks/README.md) and the exact rational
normalization of [DER-9142](../../09_information/der_9142_rational_multiplicity_normalization.md).
The proof uses the existing cycle lower bound and concentration potential
in DER-114.

## Endpoint constraints and ties

Supply two directed cycles. On each, specify its root and a distinct overlap
vertex by splitting the cycle into two nonempty arcs. The chart identifies
the two roots and the two overlap vertices and gives the remaining positions
distinct labels. Each arc has integer edge claims, nonnegative natural prices,
and a supplied least expensive edge. Let A and B be the outward and return
arc circulations and r and s their least prices.

The task is to attain the two separate cycle minima with one potential on
the chart. The comparison class consists of integer potentials on its
vertices, and the cost on each cycle is the sum of edge price times absolute
residual. With the root normalized to zero and the overlap set to z, the
exact minimum on one cycle is r|A−z| + s|B+z|. Each term follows by adding a
virtual closing edge to the relevant arc, using its required endpoint
difference as the closing correction, and concentrating the remaining
residual on a least expensive actual edge. The virtual edge has zero
residual in the attaining potential.

The free cycle minimum is min(r,s)|A+B|. When r < s, its attainable overlap
set is the singleton {−B}. When s < r, it is {A}. A positive tie gives the
closed integer interval with endpoints A and −B. When r = s = 0, every
integer attains the minimum. Therefore a joint attainer exists exactly
when the two sets intersect. The interval test computes a member of the
intersection when it exists. The arc construction then gives potentials
agreeing at both shared vertices. The theorem
`sector_joint_attainment_iff_intersection` uses the actual DER-9137
`Sector`, `localCost`, and `weight` interface with the supplied arcs
concatenated as cyclic edge lists. Its reverse direction normalizes any
joint attaining potential and recovers a common endpoint value.

For example, claims (1,0) with unit prices give overlap interval [0,1],
while claims (0,0) with unit prices give [0,0]. Concentrating at chosen
edges can give local optima with different overlap values, even though
z=0 solves both. A disjoint interval fixture and a zero-price control
check the other outcomes.

## Charge transport and normalization

A supplied cyclic chart on a carrier projects into any supplied incidence
quotient. Pull a global integer potential back along the resulting chart.
Its coboundaries telescope around the ordered cycle, including when the
quotient identifies some of its vertices. Thus gauge subtraction preserves
circulation. Relabeling the chart by a vertex equivalence or pulling back
a potential along a vertex gluing map preserves the cost for that chosen
potential, the weighted signed circulation and the separate minimum after
the induced gauge shift. The ordered edge claims and prices are carried
with the chart. Joint attainment on the two-vertex gluing is decided by the
interval result above.

Disjoint aggregation uses a partition into lists of positions and one
common total. Summing each block after dividing by the global total gives
the same list as summing the blocks first and normalizing the resulting
list. The sum is one at nonzero total. Overlap counting and independent
per-group normalization are separate operations.

For unit prices, the two charts with claims `(1,0)` and `(3,-2)` have
separate costs of one each and disjoint minimizing intervals. At shared
overlap value `z` their joint cost is
`|1-z| + |z| + |3-z| + |z-2|`. Lean checks that it is at least four
and attains four at `z=1`. With a disjoint unit-mass sector, that sector's
normalized mass changes from one third to one fifth.

A finite nonnegative rational profile of positive total is presented by
natural numerators kᵢ over a supplied positive common denominator d.
For each numerator, take one two-edge cycle with claims (kᵢ, 0) and unit
prices. Identify their roots and keep the other vertices distinct. The
separate minima are kᵢ and one potential attains their sum K. The resulting
rational blocks have squared mass kᵢ/K in sector i and total squared mass
one. These are exactly the entries of the supplied profile normalized by
its total K/d.

The incidence quotient, oriented charts, prices, grouping, and common
denominator are inputs. Selection of the chart and prices from earlier
Codex structure, simultaneous attainment with more shared vertices or
more cycles, and a general complex phase construction remain open.

## Checks

    lake env lean fm/lean/Math/WitnessedDifference/RepairMassBridge.lean
    cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_repair_mass_bridge -- --nocapture

Pinned Lean checks 22 public statements. The linked receipt records the
axioms for each declaration.
Rust enumerates 8,748 ternary triangle/square claim pairs at four price
patterns, with overlap values from −3 to 3 and internal arc values from
−4 to 4. Direct boundary-cost search and the interval test agree, with
4,998 compatible and 3,750 incompatible cases. Each compatible case
also checks the constructed endpoint certificate. Separate checks cover
the tied, disjoint, and zero-price controls, a quotient/relabel example,
and 252 exact rational profiles over three indices with numerators
0 through 3 and denominators 1 through 4, omitting zero total.

[Atlas](../../../../atlas/documentation/claims_and_dag/atlas_claim_ledger.md#der-9152) · [DAG](../../../derivation_dag.json) · [Lean](../../../../fm/lean/Math/WitnessedDifference/RepairMassBridge.lean) · [Lean receipt](evidence/lean.json) · [Rust](../../../../code/rust/checks/checks_g09/tests/test_repair_mass_bridge.rs).


## Model review

The briefs ask for proofs and countermodels under stated assumptions. The formal statements and exact checks above adjudicate the candidate claims.

| Review | Brief | Visible answer | Usage and custody |
| --- | --- | --- | --- |
| Sol design | [Brief](evidence/model_reviews/route-wave3-sol-design.prompt.md) | [Answer](evidence/model_reviews/route-wave3-sol-design.answer.md) | [Receipt](evidence/model_reviews/route-wave3-sol-design.json) |
| Sol adversary | [Brief](evidence/model_reviews/route-wave3-sol-adversary.prompt.md) | [Answer](evidence/model_reviews/route-wave3-sol-adversary.answer.md) | [Receipt](evidence/model_reviews/route-wave3-sol-adversary.json) |
| Fable scenario | [Brief](evidence/model_reviews/route-return-repair-fable.prompt.md) | [Answer](evidence/model_reviews/route-return-repair-fable.answer.md) | [Receipt](evidence/model_reviews/route-return-repair-fable.json) |
