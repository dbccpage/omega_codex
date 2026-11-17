# Test civ, slice 1: independence of witnesses (DER-10603)

Requested by Jeremy, 2026-11-17. This page is the design note for building the cognitive warfare actors and institutions up toward a test civilization, and the record of its first slice.

## What already exists

- Cognitive warfare (CW) papers are in `atlas/archive/002_cognitive_warfare` (PR #272), the Rust crate is `code/cognitive_warfare`, and M16 to M35 are DER-10563 to DER-10602.
- Institutions in Lean: `CognitiveWarfare.Source.Institution` (transmission and revision never promote a statement to authorized: `transmission_no_promotion`), `CognitiveWarfare.Source.InstitutionsCore` (DER-10601, recovery from summaries), `CognitiveWarfare.Paper002Institutions`.
- Paper 002 already says the point in prose: "Repeated paraphrases of one source do not create additional witnesses", and a summary that drops whether two experts used one witness or two loses the corroboration question.
- Paper 009's audit, ported to Rust in `papers_009_011/assertion_audit.rs`, deduplicates sources by a declared `lineage_root`. Each source names its own root; nobody walks the chain.
- The prompt civilization (PCIV) and the epistemic immune system (EIS) live in PFP, not here. PCIV nests `PromptGenome` in `PromptFamily` (shared root lineage) in `PromptSociety` (one domain protocol) in `PromptCivilization` (one global immune registry). PCIV Level 01 separates the inheritance graph (how a prompt was made) from the reference graph (what it cited). The EIS danger gate fires only on two signals and asserts they are independent (`eis/domain/danger_gate.py`, `danger_signals.assert_signals_independent`). No PFP code is copied by this slice.

## Minimum parts of a test civ

| part | what it is | in slice 1 |
|---|---|---|
| actor | anything that can hold or pass a claim: a person, an LLM, a prompt, a tool, an instrument | numbered `0..size` |
| institution | an actor or group whose statements carry a uniform (an authority mark) | `authority` flag |
| claim | one proposition the actors may hold | one claim per civ |
| channel | who took the claim from whom | `heard` lists |
| observation | an actor's direct contact with what the claim is about | `observes` flag |

## The five steps on these parts

1. Observation: an actor with `observes` set. Only these can be origins.
2. Testimony: a `heard` link. It passes a claim on; it adds no origin (`relay_inherits`).
3. Institutional authority: the `authority` mark. The count never reads it (`authority_not_counted`); an institution that observed nothing and heard nothing stands on zero witnesses (`unsourced_has_no_origin`).
4. Inference: walking `heard` back to the observers (`reach`, `origins`).
5. Belief: what an actor holds. Its independent witnesses are its origins, counted. The number of voices does not decide that count (`no_witness_count_from_voices`).

Not modelled yet: whether a `heard` record is true, whether an observer observed well, selective skepticism (different acceptance thresholds for different claims), and inference that adds content. Those are the next slices.

## Slice 1, built

`lean4/CognitiveWarfare/TestCiv/WitnessIndependence.lean`, 28 theorems, no imports, axioms within `propext` and `Quot.sound`. Headline results:

- `star_one_witness`: one observer and any number `n` of repeaters; each repeater stands on exactly 1 witness.
- `fan_k_witnesses`: `k` anonymous sources, one outlet in uniform, `n` repeaters; each repeater stands on exactly `k`, for every `k` and `n`. `six_sources_thousand_repeaters` is the instance `k = 6`, `n = 1000`: 1007 actors, 6 witnesses.
- `no_observer_no_origin`, `ring_voices_without_witness`: if nobody observed, every belief has zero origins however the actors cite each other; a ring of `n+1` citing voices has no witness.
- `no_witness_count_from_voices`: no rule reading only the number of voices returns the witness count.

Rust twin `code/cognitive_warfare/src/witness_independence.rs`, checked by `code/cognitive_warfare/tests/witness_independence.rs` (7 tests): the 1007-actor case, `fan` for all `k < 8`, `n < 40`, rings to 25 actors, and all 65,536 civs on 4 actors (any hearing pattern, cycles included, any observers), where a cycle-safe graph search, the Lean mirror at budget `size`, and transitive closure agree.

Terms of the slice: the parties share the list of actors, who observed, and who heard from whom. `reach` carries an explicit step budget; each theorem states the budget it uses (2 for a star repeater, 3 for a fan repeater). The budget is not shown sufficient in general in Lean; the Rust exhaustive test checks budget `size` on 4 actors.

## Proposed taxonomy for p_civ (for review, not built)

Jeremy asked for kingdom to species, and where prompts, replies and actors sit. A proposal that reuses PCIV's existing levels and adds the ones above them:

| rank | proposal | example |
|---|---|---|
| kingdom | what kind of carrier holds a claim: living (humans), model (LLMs, other AI), artifact (documents, instruments, code) | LLM |
| phylum | how it takes in and passes on claims: observes, relays, decides, checks | relay |
| class | which civ layer it acts in: epistemic (claims), economic (budgets, prices), immune (danger signals), governance (mandates) | epistemic |
| order | the institution it acts for, if any | an outlet, a court, Woland |
| family | PCIV `PromptFamily`: shared root lineage | one prompt lineage |
| genus | PCIV `PromptGenome`: one versioned prompt or one actor's standing policy | a system prompt |
| species | one occurrence: a single prompt or a single reply | today's reply |

On this reading a prompt is a genus member (a standing policy) and each prompt sent or reply returned is a species-level occurrence; both are actors in the sense above, since both can hold and pass a claim. The same witness count then serves every class: an economic price that ten traders quote from one feed is one witness, and an EIS two-signal gate should require two origins, not two alarms (the Rust test `two_alarms_from_one_source_are_one_witness`). Whether the ranks are right is Jeremy's call; nothing above the slice depends on them yet.

## Next slices (proposed)

1. Selective skepticism: each actor gets an acceptance threshold per claim; show two claims with the same witness count where one actor accepts one and refuses the other.
2. Record accuracy: a `heard` link that was misreported (the outlet claims six sources, has one); what a second channel can detect.
3. Bring the count to the EIS gate in PFP and to Paper 009's lineage audit, replacing declared roots with walked roots.
