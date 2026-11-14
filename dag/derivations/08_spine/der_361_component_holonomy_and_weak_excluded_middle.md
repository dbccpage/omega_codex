# DER-361. Loop-fixed values, component routes, and the logical price of gluing

## §1. Statement

Work in the heterogeneous presentation model of DER-132. A pair at an
object is loop-fixed if every closed walk based there fixes that pair.
A forest supplies a root and a walk from that root for each object.
The roots may vary along the arrows.

| Target | Lean declaration | Result |
| --- | --- | --- |
| 6. Independence of arbitrary roots | `root_loop_pairs_iff` | For any supplied forest, existence of a total assignment loop-fixed at its selected roots is equivalent to existence of a total assignment loop-fixed at every object. |
| 7. Unique gluing with component data | `component_values_iff_unique_section` | With a component index, representative in each component, and routes from the representatives, prescribed loop-fixed pairs extend uniquely to a natural section. A natural section extending these values forces the same loop conditions. |
| 8. Price of unrestricted gluing, OWE-28 | `unrestricted_gluing_implies_weak_excluded_middle` | If every heterogeneous family with a loop-fixed assignment at every object has a natural section, then every proposition satisfies `¬p ∨ ¬¬p`. |

The component hypothesis requires the component map to be constant along
each declared arrow and to send each representative back to its index.
The routes keep the data of how each object is reached. In target 6 the
assignment at the roots has the type of a section but need not satisfy
naturality.

## §2. Derivation

Transport a value from the chosen root to an arbitrary object. The
loop at that object can be conjugated back to a loop at the root.
Transport along the root path cancels its reverse, so root-fixedness
implies fixedness at the object. The reverse implication restricts
a globally loop-fixed assignment to the roots.

For the unique extension, an arrow joins objects with the same component
index. Follow the first route, cross the arrow, and return on the reverse
of the second route. The prescribed fixedness cancels that closed walk.
Naturality along the routes forces any extension with the same
representative values to agree at every object.

For the logical implication, take two Boolean observers. The identity
arrow is present on a proof of `p` and the swap arrow is present on a
proof of `¬p`. Any two available arrows have the same transport. A
nonempty closed walk gives an available sign, and that sign extends
any prescribed value at its base to a natural section of the two-object
family. Thus each object has the same supplied loop-fixed pair regardless
of the truth of `p`. If unrestricted gluing produces a natural section,
compare the first Boolean coordinates at the two objects. Equality rules
out the swap and gives `¬¬p`. Inequality rules out the identity and
gives `¬p`. The argument establishes a necessary principle. Sufficiency
of weak excluded middle and the unrestricted gluing statement remain
open in this slice.

## §3. Evidence

Lean verifies the three declarations in
[ComponentHolonomy.lean](../../../lean4/WitnessedDifference/ComponentHolonomy.lean).
See the [source-bound receipt](../../../dag/derivations/08_spine/lean_receipts/wdp_component_holonomy_verification.json).
The [Rust census](../../../code/rust/checks/checks_g04/tests/test_check_natural_section_holonomy_census.rs)
checks finite extension counts independently for every root in its test
graphs. Its two-object identity and swap controls verify that the local
loop actions coincide while the natural assignments satisfy different
relations across the objects. Lean, rather than a finite truth table,
establishes the implication for arbitrary propositions.

## §4. Provenance and scope

[OWE-28 in the Wave 4 ledger](../../../dag/derivations/integration/legacy_2026-11-09/WAVE4_OWED.md)
traces to 19L57G1 at `217130a61a1c591d42f746f7508ffa27b6f7b03b`,
`research/natural_sections/STATUS.md`. DER-132 already constructs natural
sections using roots constant along arrows. The new proofs use that
module's definition of a walk and its transport laws from Omega Codex
`368ce91b501b69ef8a09bab567e964514fc33a51`. No new choice axiom is used.
