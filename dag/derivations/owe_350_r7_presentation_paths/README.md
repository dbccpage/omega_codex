# OWE-350 · Can R7 recognize identity of presentations without losing their symmetries?

[Grade 5 acceptance tests and results](grade5_targets.md)

**Grade 5 · Open proof obligation · Six-month research program**

[Current campaign results, counterexamples and replay commands](campaign.md)

Two ways of identifying the XOR presentation with itself have different effects. One fixes `false` and the other sends it to `true`. Can an identity judgment built from R7’s own rules represent both, and exactly the structure-preserving isomorphisms between presentations?

## Starting evidence and terms

DER-701 locates the obstruction from proof-irrelevant Lean equality. DER-14302 retains automorphisms when a witnessed path carries an explicit isomorphism. `ObserverIdentity.agda` establishes `(P ≡ Q) ≃ ExplicitPresIso P Q` for varying set-valued carriers and readouts in Cubical Agda. DER-702 and DER-703 check encoded reach certificates. The new work is the passage from that word-and-certificate machinery to an internal identity judgment with transport.

> **Reconstruction note (2026-12-25).** The Cubical Agda check cited above was retired and its content reconstructed in Lean; `fm/agda` is deleted. The Lean owners are `WitnessedDifference.PresentationIdentity`, `WitnessedDifference.WitnessedIdentityGroupoid`, and `WitnessedDifference.WitnessedUnivalencePrice`, plus the residue module `WitnessedDifference.ObserverIdentity`. The per-declaration mapping and the priced gap that remains (the cubical path-level statements have no Lean `Eq` form, by DER-14302's own obstruction theorems) are recorded in [the reconstruction ledger](agda_lean_reconstruction_ledger.md). The R7 question in this dossier is unchanged. [Current DAG statement](https://github.com/dbccpage/omega_codex/blob/bb729bda59a7a25071440f5d85a99ef2e1c3296a/dag/derivation_dag.json#L43724)

The open node lists `univalent_identity_host_terms`. The comparison must preserve the carrier map, readout map, binary readout and zero predicate in both directions. Start with explicitly enumerated finite tables as the executable case. The Agda theorem also ranges over set-valued presentations without finite enumerations. Record the domain of every result and any encoding terms required to widen it.

The completed Agent 1 effort worksheet records row 2 as Grade 5 (frontier, open-ended). Its recorded basis is reproduced here from `agent-1-graded.tsv` (SHA-256 `e39066eb3d18de05ddf1caf8220537ebe95b2b249b05dbbb203cbd1f436d7458`). The repository worksheet supplies the corresponding assignment. [Assignment row 2](https://github.com/dbccpage/omega_codex/blob/bb729bda59a7a25071440f5d85a99ef2e1c3296a/dag/derivations/integration/effort_review_4x550/agent-1.tsv#L3) · [Grading rubric](https://github.com/dbccpage/omega_codex/blob/bb729bda59a7a25071440f5d85a99ef2e1c3296a/dag/derivations/integration/effort_review_4x550/README.md#grading-scale)

> Cubical ObserverIdentity supplies both maps on set-valued carriers, while whether R7's own checker induces those paths is unresolved.

**Proof and replay owners.** [Lean reconstruction ledger](agda_lean_reconstruction_ledger.md) · [Cubical reference (retired 2026-12-25; commit-pinned)](https://github.com/dbccpage/omega_codex/blob/bb729bda59a7a25071440f5d85a99ef2e1c3296a/agda/ObserverIdentity.agda) · [Toolchain and XOR replay (retired 2026-12-25; commit-pinned)](https://github.com/dbccpage/omega_codex/blob/bb729bda59a7a25071440f5d85a99ef2e1c3296a/agda/README.md) · [DER-14302 and finite controls](https://github.com/dbccpage/omega_codex/blob/bb729bda59a7a25071440f5d85a99ef2e1c3296a/dag/derivations/08_spine/der_14300_witnessed_identity_stage3.md) · [R7 reach-certificate owner](https://github.com/dbccpage/omega_codex/blob/bb729bda59a7a25071440f5d85a99ef2e1c3296a/lean4/Computation/ReachCertificate.lean) · [DER-703 wire encoding](https://github.com/dbccpage/omega_codex/blob/bb729bda59a7a25071440f5d85a99ef2e1c3296a/dag/derivations/08_spine/der_703_checker_inputs_are_words.md)

## Before the first proof attempt

Start at `350-A`. The reach checker receives the rule list, endpoints and certificate. Record whether the consumer retains the accepted word or only its Boolean verdict. Freeze the eligible rules and state which invariant each must preserve before searching for transport. As a negative control, supplying a new rewrite from the code of P to the code of a nonisomorphic Q can make reach succeed. Inspect the surviving certificate to see whether a carrier and readout action can actually be recovered. [Search tasks and return terms](../integration/grade5_directed_search/README.md)

Check both directions. Decoding an encoded isomorphism must recover both maps even on unused readout symbols. Re-encoding a decoded path needs a derivable congruence compatible with composition. Inserting an identity step should be harmless, while the two XOR loops have distinct actions. Adjacent transpositions acting on enumerated tables offer a candidate finite syntax. Connecting those generators and relations to eligible R7 rules is a further obligation.

- **Assuming the desired equivalence by definition.** Treat `WPath` and `ExplicitPresIso` as reference results. Require an object-language derivation and a sound interpretation of its rules for every constructed path.
- **Mistaking common verdicts for equal paths.** Keep accepted proof data available after checking. Compare paths by their declared equality and by their action, including off-image readout values.
- **Silently shrinking the domain.** An algorithm on finite tables has a completeness statement indexed by their encodings. An extension to arbitrary set-valued presentations needs a separate bridge or a precise expressivity obstruction.

## Weekly milestones

Plan for 26 weeks, Monday 23 November 2026 through Sunday 23 May 2027. Dates are Friday review targets. Each row describes evidence to bring to that review. Use week 8 to decide whether R7 retains enough information to transport a point.

| Week | Review by | Expected evidence |
| --- | --- | --- |
| 1 | 2026-11-27 | Freeze the eligible R7 rule list or schema, semantic invariant and retained fields of encodeInput. Try an added target-specific rewrite between nonisomorphic presentations (350-A). Record any missing rule authority. |
| 2 | 2026-12-04 | Copy the observer fields and preservation laws into a comparison table across Lean, Agda and the proposed R7 judgment. Mark the source of each field. |
| 3 | 2026-12-11 | Independently enumerate maps for a rigid singleton, XOR, and a singleton whose constant readout z leaves u,v unused and zero holds exactly at z. Check counts 1, 2, 2 and retain the maps (350-B). |
| 4 | 2026-12-18 | Specify the two comparison maps and both desired inverse laws. Declare which equality is used for words, paths, maps and homotopies. |
| 5 | 2026-12-25 | Design codes for finite carrier tables, readouts and zero predicates. Check decoding after relabelling each carrier independently. |
| 6 | 2027-01-01 | Specify a word for a candidate transport and its endpoints. Test one ill-typed composition and one map that preserves the binary output while failing to preserve zero. |
| 7 | 2027-01-08 | Try interpreting the first eligible primitive from week 1. Require its invariant on all inputs and list any extra constructors in a separately named extension (350-C). |
| 8 | 2027-01-15 | Compare the XOR identity and flip after the actual consumption step. With only the verdict the actions collide. If the word survives, look for a sound decoder or identify its first missing primitive. |
| 9 | 2027-01-22 | Give semantics to each supported primitive path step. Show it preserves all observer fields or exhibit the exact step that fails. |
| 10 | 2027-01-29 | Prove that composition of sound step interpretations is sound. Test that transport on a carrier point agrees before and after spelling a harmless identity step. |
| 11 | 2027-02-05 | Construct an internal identity path and a candidate inverse for a reversible step. Check left and right cancellation on an actual certificate. |
| 12 | 2027-02-12 | Encode a finite isomorphism as a word and derive its acceptance from the rules. Use two different enumerations of the same isomorphism. |
| 13 | 2027-02-19 | At midpoint require a soundness theorem and an explicit return map on the finite fragment, or a checked fragment model explaining which map is missing. |
| 14 | 2027-02-26 | Check that decoding an encoded isomorphism recovers both maps pointwise, including readout values outside the image of the binary readout. |
| 15 | 2027-03-05 | Investigate the other round trip. Give a derivable homotopy between a path and the re-encoding of its interpretation, or find two unjoinable representatives. |
| 16 | 2027-03-12 | Check that the selected homotopy respects concatenation on both sides. Retain one example for which raw word equality is too strict. |
| 17 | 2027-03-19 | Replay XOR identity and flip as internal loops. Show they stay distinct by the transport evaluator; if they collapse, isolate the rule that identifies them. |
| 18 | 2027-03-26 | Compare a rigid observer, XOR, and an observer with spare readout symbols. Calculate automorphisms independently from finite permutations and compare actual maps. |
| 19 | 2027-04-02 | Extend to differently named carriers and readouts. State which inverse law is invariant under changing their codes. |
| 20 | 2027-04-09 | Audit the scope against the Cubical theorem. Specify any universes, computable presentations or enumeration data needed for a general statement. |
| 21 | 2027-04-16 | Try a separating interpretation of all retained R7 rules where the desired internal equivalence fails. Check each rule, including the treatment of certificates. |
| 22 | 2027-04-23 | Mutate the checker by forgetting the readout map, the inverse or the proof data. Find a different small fixture that rejects each semantic error. |
| 23 | 2027-04-30 | Replay the pinned Agda examples as reference checks and the native R7 word checker on its own fixtures. Record their judgments in separate columns. |
| 24 | 2027-05-07 | Read the formal proof for every use of host univalence or proof irrelevance. Mark the first rule where either enters the object-language argument. |
| 25 | 2027-05-14 | Ask a reviewer to recover both XOR transports from accepted words and to challenge the claimed domain with an unencoded presentation. |
| 26 | 2027-05-21 | Deliver the internal equivalence on its proved domain, or the sound countermodel and the least additional rule actually tested. Record separately whether OWE-350’s full scope was reached. |

## Six-month decision

Full closure needs an interpretation of the actual internal judgment, both inverse laws on the claimed class, and retention of the two XOR loops. A checked boundary at Boolean reach, or a complete finite fragment with an explicit encoding restriction, is a defensible six-month result. The Cubical reference remains evidence about its own host.
