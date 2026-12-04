# Test civ, slice 1: independence of witnesses (DER-10603)

Requested by Jeremy, 2026-11-17. This page is the design note for building the cognitive warfare actors and institutions up toward a test civilization, and the record of its first slice. Revised the same day after Jeremy's review of PR #296: closed actor carrier, per-signal provenance, and the PCIV identity model for the taxonomy.

## What already exists

- Cognitive warfare (CW) papers are in `atlas/archive/002_cognitive_warfare` (PR #272), the Rust crate is `code/rust/src/cognitive_warfare`, and M16 to M35 are DER-10563 to DER-10602.
- Institutions in Lean: `CognitiveWarfare.Source.Institution` (transmission and revision never promote a statement to authorized: `transmission_no_promotion`), `CognitiveWarfare.Source.InstitutionsCore` (DER-10601, recovery from summaries), `CognitiveWarfare.Paper002Institutions`.
- Paper 002 already says the point in prose: "Repeated paraphrases of one source do not create additional witnesses", and a summary that drops whether two experts used one witness or two loses the corroboration question.
- Paper 009's audit, ported to Rust in `papers_009_011/assertion_audit.rs`, deduplicates sources by a declared `lineage_root`. Each source names its own root; nobody walks the chain.
- The prompt civilization (PCIV) and the epistemic immune system (EIS) live in PFP, not here. PCIV nests `PromptGenome` in `PromptFamily` (shared root lineage) in `PromptSociety` (one domain protocol) in `PromptCivilization` (one global immune registry), and separates immutable prompt material (`PromptGenomeV1`) from executions (`ExecutionOccurrenceV1`). PCIV Level 01 separates the inheritance graph (how a prompt was made) from the reference graph (what it cited). The EIS danger gate distinguishes a detector match from host-observed damage and refuses reuse of producer, predicate, Signal 1 digest, or overlapping evidence spans (`eis/domain/danger_signals.py` `assert_signals_independent`, `eis/domain/danger_gate.py` `evaluate_independent`). No PFP code is copied by this slice.

## Minimum parts of a test civ

| part | what it is | in slice 1 |
|---|---|---|
| actor | anything that can hold or pass a claim: a person, an LLM, a prompt execution, a tool, an instrument | the elements of `Fin size` |
| institution | an actor or group whose statements carry a uniform (an authority mark) | `authority` flag |
| claim | one proposition the actors may hold | one claim per civ |
| channel | who took the claim from whom | `heard`, a list of actors of the same civ |
| observation | an actor's direct contact with what the claim is about | `observes` flag |

## The five steps on these parts

1. Observation: an actor with `observes` set. Only these can be origins.
2. Testimony: a `heard` link. It passes a claim on; it adds no origin (`relay_inherits`).
3. Institutional authority: the `authority` mark. `reach` never reads it (`authority_not_counted`, and on the same carrier `authority_same_origins`); an institution that observed nothing and heard nothing has zero origins (`unsourced_has_no_origin`).
4. Inference: walking `heard` back to the observers (`reach`, `origins`).
5. Belief: what an actor holds. Its origins are counted. The number of voices does not decide that count (`no_witness_count_from_voices`).

What the slice establishes is narrow: it counts distinct declared observing actors reachable through the supplied hearing graph. Using that count as independent corroboration needs further terms: observation identity (one observer under two names), shared sources outside the graph, and the independence policy that applies. Not modelled yet: whether a `heard` record is true, whether an observer observed well, and inference that adds content.

## Slice 1, built

`fm/lean/CognitiveWarfare/TestCiv/WitnessIndependence.lean`, 36 theorems, no imports, axioms within `propext` and `Quot.sound`. Actors are `Fin size`, so `heard` cannot name an actor outside the civ and every query names an actor of it. Headline results:

- `star_one_witness`: one observer and any number `n` of repeaters; each repeater has exactly 1 origin.
- `fan_k_witnesses`: `k` anonymous sources, one outlet in uniform, `n` repeaters; each repeater has exactly `k` origins, for every `k` and `n`. `six_sources_thousand_repeaters` is the instance `k = 6`, `n = 1000`: 1007 actors, 6 origins.
- `no_observer_no_origin`, `ring_voices_without_witness`: if nobody observed, every belief has zero origins however the actors cite each other; a ring of `n+1` citing voices has none.
- `no_witness_count_from_voices`: no rule reading only the number of voices returns the count.

Rust twin `code/rust/src/cognitive_warfare/src/witness_independence.rs`. `Civ::new` refuses unequal table lengths and dangling hearing endpoints, the fields are private, and a query for an actor outside the civ returns `CivError::UnknownActor`. Its crate tests `code/rust/src/cognitive_warfare/tests/witness_independence.rs` (9 tests) cover the refusals, the 1007-actor case, `fan` for all `k < 8`, `n < 40`, duplicate hearing edges and extra repeaters, rings to 25 actors, and all 1,048,576 civs on 4 actors (any hearing subset including self-links, any observers), where a cycle-safe graph search, the Lean mirror at budget `size`, and transitive closure agree. The local gate `cw_witness_independence` in `operations/cicd/gates.toml` runs them when the crate's files change.

Terms of the slice: the parties share the list of actors, who observed, and who heard from whom. `reach` carries an explicit step budget; each theorem states the budget it uses (2 for a star repeater, 3 for a fan repeater). That budget `size` always suffices (every reachable origin has a path within `size` steps of this evaluator) is owed as OWE-8035; the Rust exhaustive test checks it on 4 actors only.

## Origins and the EIS two-signal gate

Origin sets give provenance deduplication for candidate signals. They supplement the existing typed EIS independence checks; a union containing two origins is not sufficient to authorize a two-signal decision. The union loses which alarm supplied which support: two alarms with the same support, one alarm supplied twice, and an alarm with support beside one with none all have a union of two origins (Rust test `union_size_is_not_two_signal_independence`).

So origins are kept per signal (`signal_origins`), beside the signal kind, producer, predicate, evidence digest and spans that the EIS gate already checks. `provenance_separated` (both signals have support, and their origin sets are disjoint) is a necessary condition only; the EIS checker stays as it is.

## Taxonomy for p_civ (proposal, revised)

Keep PCIV's identity model. Carrier, role, domain, institution, ancestry, policy version and execution cross one another (one actor can observe and relay, act in several domains, and serve different institutions on different occasions), so they are attributes and scoped relations, not ranks of one tree. Kingdom-to-species labels can serve as a browsing vocabulary over them.

| concept | representation |
|---|---|
| carrier (human, LLM, artifact), role (observe, relay, decide, check), domain (epistemic, economic, immune, governance), institution | attributes or scoped relations |
| civilization, society, family | existing PCIV organization records |
| versioned prompt policy | `PromptGenomeV1` |
| species, if kept | a declared class of contracts or behaviours under a stated comparison |
| one execution | `ExecutionOccurrenceV1` |
| reply | output packet referenced by an occurrence |
| witness | observation record with producer, claim, evidence references and receipt |

A prompt and a reply can both be vertices of a provenance graph; that does not make them new genomes or observing actors. Inheritance (how a prompt was made), citation (what it retrieved) and claim transmission (`heard` here) stay three separate graphs: walking `heard` never turns a citation into prompt ancestry.

## Next slice (proposed): observation identity and per-signal provenance

Acceptance tests:

1. Finite-domain refusals stay in force (dangling endpoints, unequal lengths, unknown actors).
2. Relay invariance: adding repeaters or duplicate hearing edges changes neither origins nor the gate decision.
3. Alarm separation: duplicate alarms, identical support, and an unsupported second alarm cannot pass a declared two-signal contract through union size.
4. The existing EIS regressions stay `TWO_SIGNAL_COLLAPSE`: repeated predicate, reused Signal 1 digest, overlapping evidence.
5. Occurrence invariance: 1,000 executions of unchanged prompt material create occurrences without splitting genome identity.
6. Conflicting records: "six sources" against "one source" is recorded as a disagreement with a comparison obligation; the larger count does not settle it.

Selective skepticism (per-actor thresholds) comes after: what matters is whether a decision survives changes that should not matter.
