# Five finite identification censuses

The source starts with 19 replay-certified genesis states. Each is run under two measures. The first minimizes the number of items. The second uses total arity of new forms to break ties. Both allow up to two items and form arity at most two. Reading P keeps standing separation requirements. Reading R retracts them before identification. The alternating policy switches between identification and separation. The tree builder uses a 15-round bound and a 250-node guard. [Source rules](https://github.com/dbccpage/19L57G1/blob/217130a61a1c591d42f746f7508ffa27b6f7b03b/research/identification_dual/dual.py) · [Source claims ID-07, ID-09–ID-12](https://github.com/dbccpage/19L57G1/blob/217130a61a1c591d42f746f7508ffa27b6f7b03b/research/identification_dual/CLAIM_LEDGER.md)

The worksheet lists OWE-6210–6214 as ready and leaves the grades blank. This packet assesses each as Grade 3 under the finite-census criterion. Each row combines the source enumeration with a separate check of its transitions, profiles, orbit coverage or refusal witnesses. [Worksheet](../effort_review_4x550/agent-4.tsv#L298-L302) · [Grading rubric](../effort_review_4x550/README.md)

## OWE-6210

Across both measures, 218 of the 288 accepted plain-R transitions contain a uniform rule. In 164 it is the only item. None adds a form. For each starting state, the two measures produce the same ordered nodes, edges, responses and targets after dropping the edge cost. The replay compares the full records before hashing them. The exported second cost coordinate distinguishes the measures even at the first g00 transition, whose costs are [1, −1] and [1, 0]. The Lean declaration is `accepted_identifications`. [Formal census](../../../../lean4/Reasoning/GradeThree/Identification.lean) · [Receipt](Identification.json)

## OWE-6211

All 38 plain-R graphs reach only all-collapsed leaves, 210 terminal nodes in total. The replay enumerates profiles by filling each context hole with the tested datum. It checks that the number of distinct profiles falls along every accepted edge and equals one at every leaf. A longest-path recurrence over the outgoing edges bounds every maximal branch by the initial datum count minus one. Every node is reachable from its root. The Lean declaration is `bounded_branches`. The unrestricted termination conjecture in source ID-14 lies beyond this finite census. [Formal census](../../../../lean4/Reasoning/GradeThree/Identification.lean) · [Receipt](Identification.json)

## OWE-6212

Switching at the 210 plain-R leaves clears both requirement stores. The replay enumerates the datum and form bijections preserving arity, instances and rules and checks the least representative of every unordered-pair orbit against the reversal table. Across all 544 orbits, the minimum item count is two. All 3,040 reported minimum response classes add a fresh form and none instantiates an already ruled form. The Lean declaration is `reversal_minima`. [Formal census](../../../../lean4/Reasoning/GradeThree/Identification.lean) · [Receipt](Identification.json)

## OWE-6213

All 38 P trees have one node, zero edges and a root marked terminal without a response. Seven genesis states each refuse a never-required pair under both measures. In g05, the sole binary form initially contains (1,1) and (1,2). Identifying 0 with 1 requires the old relation to contain (0,0), (0,1), (1,0) and (0,2) as well. Two insertions cannot supply those four cells. Adding data or forms preserves these old-context distinctions. Flooding the original form by a rule equalizes all three old profiles. The remaining one item cannot both add a new form and instantiate it to preserve a standing separation of 2 from 0 and 1. The input record binds this example to the census. Lean checks the 100 choices of zero, one or two old-cell insertions, with 9 as the unused index. The declarations are `preserved_separations` and `g05_two_insertions`. [Formal census](../../../../lean4/Reasoning/GradeThree/Identification.lean) · [Receipt](Identification.json)

## OWE-6214

No alternating edge admits a fresh datum or decreases the number of ruled forms. Exactly 18 of the 38 runs have consecutive identification fixpoints with equal ruled-form counts along some branch. At every such flat cycle the later fixpoint has more unruled forms fully saturated by instances. Saturation here means every tuple of the form's arity occurs among the explicit instances. The replay follows the graph while retaining the previous identification fixpoint and counts saturation directly from the endpoint regimes. Every alternating leaf reaches the round or node bound. The Lean declaration is `alternating_exhaustion`. [Formal census](../../../../lean4/Reasoning/GradeThree/Identification.lean) · [Receipt](Identification.json)

## Replay

From the Omega root, set `legacy` to a 19L57G1 checkout containing commit `217130a61a1c591d42f746f7508ffa27b6f7b03b`. The projection reads the Git blob at that commit and checks uncompressed SHA-256 `ce6254c38fd5bf7613ed21d9b876fef17e57f433ff1aba53e499dc3d71090f4b`. It recomputes each of the 38 input rows and compares them with the Lean literals. Lean checks the six census and witness declarations on those inputs. All six have empty axiom inventories. The source's own test reruns the candidate search and compares the complete trees, probes and summary to the archived export. [Projection](replay.py) · [Pinned export](https://github.com/dbccpage/19L57G1/blob/217130a61a1c591d42f746f7508ffa27b6f7b03b/research/identification_dual/receipts/full/identification_dual_full.json.gz)

```sh
python3 dag/derivations/integration/grade_three_identification/replay.py "$legacy"
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module Reasoning.GradeThree.Identification --verify-receipt
```

Run the source commands in the pinned checkout.

```sh
cd "$legacy/research/identification_dual"
python3 verify_pins.py
python3 -m unittest -v test_dual.ReceiptTests.test_receipts_regenerate_identically
```
