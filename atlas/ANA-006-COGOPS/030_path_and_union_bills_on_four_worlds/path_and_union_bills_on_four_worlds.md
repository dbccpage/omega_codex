# Path and union bills on the four-world fixture

Decode every world in the four-world fixture. The comparison class is decoding trees and static panels whose probes are the three unit-cost identities `group`, `low`, and `high`. Path cost is the largest branch sum. Union cost counts each distinct probe identity once.

The displayed tree asks `group`, then `low` or `high`. Its unit path cost is 2, and it returns the world it reads. Every static panel that decodes the four worlds uses all three identities. Every exact decoding tree uses all three identities somewhere in its support. The source statement adds that a correct tree need not have path cost exactly 2. The checked declarations show the displayed cost 2 and the three-identity support. They do not, by themselves, exhibit a second tree with a different path cost.

The task, comparison class, and cost above apply only to this fixture and these three unit-cost identities. They are not a bound on other evaluators. The six global, per-fibre, and adaptive optima, and a general optimizer inequality, stay a written argument plus the solver contract. This manuscript does not state the joint-ban obstruction or the disjoint-support fact. Those are separate manuscripts.

[Institutional Darkening, §7](../../../../../experiments/007_institutional_darkening/paper.md) · [IDA-P05](../../../../../experiments/007_institutional_darkening/paper_claim_ledger.md) · [`four_world_tree_cost_two`, `four_world_panel_requires_all_three`, `four_world_union_vs_path_billing`](../../../../fm/lean/Math/CognitiveWarfare/ObserverCompletion.lean)

## Supporting material

[Four-world comparison in the observer completion derivation](../029_when_a_joint_ban_leaves_every_panel_split/CAND-03_constrained_observer_completion_hierarchy.md).
