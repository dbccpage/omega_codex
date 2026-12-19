# C3

An apartness-first signature defines object-level sameness as the absence of apartness.
Cotransitivity gives transitivity of that sameness. Recovering host equality needs tightness.
A listed class changes what a bill forces. It still uses an ambient Lean universe.
DER-401 bounds three comparison classes. Its example at the next universe level supplies another pair.

| Statement | Lean name (namespace `Unnamed.ApartFirst`) | Axioms | Status |
|---|---|---|---|
| Complement of cotransitive apartness is an equivalence | `same_equivalence` | none | FORCED |
| Irreflexivity and symmetry alone allow non-transitive sameness | `same_can_fail_transitivity` | none | FORCED |
| Tightness recovers the C2 partner form | `tight_pair_gives_ends` | none | PRICED |
| C2's partner graph already supplies cotransitivity and a tight apartness presentation | `single_orbit_apart` | none | FORCED |
| A cotransitive apartness pair can fail tightness on its host carrier | `cotransitive_pair_can_fail_tightness` | none | FORCED |
| The observer cotransitivity schema of DER-90 is WLEM | `observer_cotransitivity_price` | none | PRICED |
| A singleton catalogue forces absence of a third place, which the all-models bill fails to force | `restricted_forcing_can_be_stronger` | propext, Quot.sound | FORCED |
| C2's map-class result restricts to a catalogue | `relative_unique_map_class` | Quot.sound | FORCED |
| Unit and Empty give an exhaustive distinct pair of types at the next universe level | `distinction_at_type_level` | none | FORCED |

## What is owed

| Review question | Result within the declared class |
|---|---|
| L1. Supply of two | ADMITTED host distinction. DER-401 already exhibits `sum_two`, `prop_two`, `bool_two`, `option_two` and `unit_ne_empty`. Two chosen propositions form a subtype and need a partner presentation. C5 checks the three doors as objects. The two-proposition door is an object with negation, and the isomorphism to Bool is equivalent to DER-400’s unique choice into Bool. The `TypePair` example also has two distinct points, supplied by the universe and inhabitation of Unit versus Empty. It uses a larger universe than C2's carrier and reuses DER-401's `unit_ne_empty`. OPEN is a closure or classification theorem for a grammar covering all Lean type formers. |
| L2. Identity before difference | REMOVED at the level of the signature `Signature.apart` and the definition `Same`. PRICED for comparison to host equality by `Tight`. Cotransitivity suffices for equivalence, while the finite countermodel refutes equivalence without a further law. WLEM prices the observer schema specifically. The single-orbit graph itself needs no WLEM. The cotransitive four-point fixture has two sameness classes, each with two host points. It satisfies the apartness-first pair signature and refutes tightness. Lean equality still occurs in the bridge and in the host. |
| L3. Quantification over all models | REMOVED from the target quantifier in `ForcedOn` and `HasUniqueMapsOn`. A supplied index and object family remain. `restricted_forcing_can_be_stronger` shows the change of scope matters. OPEN is a universe-free statement or a catalogue proved to detect every consequence of the original bill. |
| L4. Two end maps | REMOVED from C2's `Ends` signature. Free exchange and coverage remain on the bill. `partner_supported` and `iso_bool` measure their content. |
| L5. Direction | REMOVED from the partner form and quotient map comparison. PRICED for the ordered comparison by C2's `BinarySelection` in the uniform extraction task. No time order is supplied in `Pair` or `Ends`. |
| L6. Readout | `ApartFirst.Signature` supplies its own irreflexivity law. C2's graph proof uses host equality directly. OPEN is a representation-independent statement relating this law to a performed readout. |

## Existing work

The audits are per theorem in [HOST_CENSUS.md](HOST_CENSUS.md). They use Omega
Codex at `0fe1da579f0bb67baf650fe6ee79447f995c61bc` and C2 at `58951621`.
Genesis already has `Apartness.indist_equivalence` and its insufficiency
countermodels. That logical step is reused as a comparison. The tight bridge
to C2 and the restriction of forcing and uniqueness are the additions here.
The archive and the integration registry were treated as read-only.

The [review statement mutations](../C6/REVIEW_MUTANTS.md) cover the additional theorems in this slice.
