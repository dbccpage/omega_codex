# What a visible trace determines, and what component gluing costs

DER-16040 continues DER-56 and DER-361. It addresses OWE-08 and OWE-28 from the recorded DAG and the natural-sections study at `19L57G1@217130a`. The two arguments have different terms.

## OWE-08 — hidden sheets and ten positions

Even with every starting state and arbitrarily long histories of the visible bit, a reader cannot decide whether the second iterate has a fixed point. The sheet-flipping and trivial lifts have the same trace at every horizon and opposite answers. Three distinct length-three windows can also share positions on a six-slot board while keeping a separate anchor. These are explicit countermodels to forcing both conclusions from the original observations alone.

For the stronger task of writing nine probe positions and an anchor independently, two logical positions sharing a slot fail on a Boolean labeling that distinguishes them. Conversely, an injective assignment realizes every labeling. On these terms the required capacity is at least ten. OWE-08 remains open for a mechanism that supplies this independence and the hidden two-step distinction from the original reconstruction.

The [OWE-08 follow-up](owe_08_probe_and_lift_selection.md) tests the C4 shared-setting handoff on both lifts and one simultaneous endpoint specimen on the overlapping windows. It identifies the terms each test still needs upstream.

## OWE-28 — arbitrary families

For an arbitrary setoid, take its elements as objects and related pairs as arrows. The fiber at an element contains Boolean-tagged representatives of its class. Transport keeps the representative and its tag. Choosing the element itself with both tags gives a local pair fixed by every loop. A global section selects representatives consistently. On the two-element setoid identifying the elements exactly when a proposition holds, comparing their selected representatives decides the proposition. Thus unrestricted gluing entails excluded middle.

The three-element Heyting chain validates weak excluded middle at every element and refutes excluded middle at its middle element. This separates the two propositional principles. The exact weak-excluded-middle equivalence for the sign-family restriction remains DER-14502. For an arbitrary family a choice operation suffices by selecting a root for each component and a route to each object. The constructive theorem takes that operation as an explicit parameter. The companion Lean theorem instantiates it with `Classical.choice`. An exact weakest sufficient principle for all families is outside this statement.

[Constructive statements](../../../lean4/WitnessedDifference/TraceAndGluing.lean) · [Lean receipt](evidence/lean_receipts/trace_and_gluing_verification.json) · [Classical host instance](../../../fm/lean/Math/WitnessedDifference/ClassicalComponentGluing.lean)
