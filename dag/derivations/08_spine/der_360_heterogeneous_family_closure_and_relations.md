# DER-360. Heterogeneous presentation families and relations among arrows

## §1. Statement

A family supplies its objects, carrier and readout types at each object, and
a presentation isomorphism for each declared arrow. A section chooses an
admissible ordered pair at every object. Naturality says that each declared
arrow carries the selected pair at its source to the selected pair at its
target.

| Target | Lean declaration | Result |
| --- | --- | --- |
| 1. Heterogeneous closure, OWE-32 | `heterogeneous_closure_naturality` | The same section is natural on the declared arrows exactly when it is natural on the closure by walks. |
| 2. Relations among arrows, OWE-31 | `RelatedWalk.groupoid_laws`, `related_closure_naturality` | The quotient of walks by the generated congruence has identity, inverse and associative composition. When the supplied equations respect the arrow interpretations, the quotient imposes exactly the original section equations. |
| 3. Exact compatibility of equations, OWE-31 | `relation_descent_iff` | The full presentation isomorphism descends to the quotient exactly when each declared equation already holds as an equality of records. |
| 4. Loop actions under closure, OWE-33 | `closed_walk_actions_iff`, `closure_exposes_undeclared_obstruction` | The full set of closed-walk actions on admissible pairs is invariant. A fixed-point-free action can appear as an endomorphism in the closure even when the original family has no declared endomorphisms. |
| 5. Heterogeneous crossing, OWE-29 | `heterogeneous_crossing_decided` | A supplied isomorphism from Bool to Fin 2, also on readouts, gives a one-arrow family with a natural section. Adding a flipped parallel arrow gives a family with none. |

## §2. Derivation

Interpret a word using the full isomorphism record. Naturality runs backwards
using the inverse pair law and extends forwards along words by induction.
Conversely, the one-letter word recovers each declared arrow.

The groupoid congruence contains the declared parallel equations and the
unit, associativity and inverse laws, and is stable under concatenation
and reversal. Interpretation respects this congruence by the record laws
of DER-700. The necessary direction of descent applies a purported
interpretation to the equality in the quotient given by a declared equation.
Both endpoint maps in the record matter. DER-700's off-image readout example
shows why agreement on admissible pairs alone does not suffice.

A walk in the free closure concatenates the original walks interpreting
its forward steps and their reverses for its backward steps. Flattening
preserves the action on every pair. Conversely, a single forward step in
the closure realizes any original closed walk. An obstruction specified as
a fixed-point-free transport therefore survives with its action intact.
In the parallel crossing fixture the forward flipped arrow followed by
the reverse of the plain arrow gives exactly the Boolean swap. Each arrow
can be a crossing while the composite is a loop.

## §3. Evidence

Lean 4.33.0 checks the seven declarations named above in
[FamilyRelations.lean](../../../lean4/WitnessedDifference/FamilyRelations.lean).
The [source-bound receipt](../../../dag/derivations/08_spine/lean_receipts/wdp_family_relations_verification.json)
records only `propext` and `Quot.sound` where used.

The [Rust census](../../../code/rust/checks/checks_g04/tests/test_check_natural_section_holonomy_census.rs)
compares direct reachability on object/permutation states with the generator
closure on all 2,401 assignments of an absent edge or one of six
permutations to four edge slots. The graph includes a parallel slot and an
isolated object. It tests every base and point, compares naturality before
and after adding reachable transports from that base, and checks uniqueness
of each valid extension within its component. A four-record fixture checks
all 64 subsets of its equation list, including a disagreement visible only
in the readout map.

## §4. Provenance and scope

The four legacy questions CF-18 and the crossing question are recorded in
[the Wave 4 ledger](../../../dag/derivations/integration/legacy_2026-11-09/WAVE4_OWED.md).
The legacy source is 19L57G1 at `217130a61a1c591d42f746f7508ffa27b6f7b03b`,
`research/closed_family/CLAIM_LEDGER.md` and `STATUS.md`, and
`research/family_embedding/STATUS.md`. The record laws had already been
proved in DER-700. The new results use only the Omega Codex implementations
of those laws and DER-132's walks, from `368ce91b501b69ef8a09bab567e964514fc33a51`.
The declared isomorphisms and equations are external inputs. The quotient
construction imposes no operational interpretation or procedure by which
witness obtains a pair. The invariant is the set of actions, with explicit
translations of witnesses. The presented words themselves can change.
