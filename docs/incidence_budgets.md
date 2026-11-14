# Occupant budgets from locally distinct incidences

This slice extends [the incidence identity model](incidence_identity.md) at
`580fe8588dc1fadb775b9b5ad1c1b2f0d58951a7`.
It supplies an incidence index, two poles per incidence, a declared link relation,
and equality in the host. An occupant is a value of the filling. Each incidence
requires different occupants at its two poles.

| Target | Lean theorem | Result |
| --- | --- | --- |
| 8. Finite occupant budgets | `occupant_budget_iff_coloring` | A filling with at most k occupants exists exactly when the quotient by declared equality has a proper k-colouring of the edges between the poles of each incidence. A collapsed incidence gives a loop and prevents a colouring. |
| 9. Two-occupant consistency | `two_occupants_iff_no_odd_closed_walk` | Give each link a parity equal to the XOR of its two pole labels. For a rooted connected incidence graph with decidable odd reachability from the root, a Boolean filling exists exactly when every closed walk has even parity. |
| 10. Global counts under local two-ness | `unlinked_realizes_every_budget` | On n unlinked incidences, every count from 2 through 2n is realized by a locally distinct, surjective filling. In particular, local two-ness places no constant bound on the number of occupants across arbitrarily many incidences. |

For target 8, a filling factors through the quotient by the earlier universal
property. A proper colouring composed with the quotient map gives a filling.
For target 9, a two-occupant filling fixes the orientation of every incidence.
The parity of a walk gives the XOR of the orientations at its ends, which
vanishes for a closed walk. Conversely, set the orientation at an incidence
using odd reachability from the root. Two paths to that incidence must have
the same parity, since composing one with the reverse of the other yields a
closed walk. For target 10, assign distinct values to the first k poles in
index order, then use the local pole label as the value for each remaining
pole. The one incidence that may straddle the cutoff still has distinct
values because the retained pole has an even index.

The [graph encoding](../dag/derivations/08_spine/der_362_graph_colouring_and_incidence_budgets.md)
gives the converse reduction and forces arbitrarily large budgets on cliques.

The model begins after local distinction and uses externally supplied links.
The rooted criterion includes a decision procedure as a hypothesis. It does
not give witness an internal observation or decision procedure.

Lean checks three public theorems in [IncidenceBudgets.lean](../lean4/IncidenceBudgets.lean).
The [receipt](../dag/derivations/integration/lean_receipts/incidence_budgets_verification.json) records the axiom dependencies.
The [Rust spine tests](../code/rust/tests/spine/distinction.rs) compare quotient colourings
and parity reachability against direct enumeration of locally distinct partitions on
all 4,096 subsets of the 12 unordered cross-incidence links on three incidences.
This census excludes within-incidence links and does not enumerate directed link
relations separately. The tests also check the surjective construction up through
40 incidences.
