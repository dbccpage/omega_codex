# DER-16118: Rust census of the anonymous witness step

The Lean module `WitnessedDifference.AnonymousWitnessStep` states four results and no others.

`swap_twice` says that exchanging two sites, and exchanging them again, returns the site.

`fixed_of_third_site` says that a deterministic unary update which commutes with every transposition fixes every site, on a carrier where every distinct pair has a third site.

`no_new_observation` says that, on those same terms, the observation of a later iterate equals the observation of the start.

`bool_escape_ends` says that on `Bool`, the second iterate equals the start or equals the first iterate. Commutation with a transposition is not a hypothesis of that result.

The Rust census is `code/rust/math/information_theory/succession/anonymous_witness_step.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`.

- Task: decide whether one deterministic unary update that commutes with every transposition moves a site, and whether a later observation then differs from the initial value. Comparison class: carriers of size `0` through `5`, every total step on that carrier, and every observation into `{0, 1}`, along runs of length `0` through `8`. Cost: the number of sites. Sizes `0`, `1`, `3`, `4`, and `5` have a third site for every distinct pair, and the only commuting step on each of them is the identity, so those observations stay put. Size `2` has no third site. The transposition there commutes with every transposition and moves both sites, and the observation that separates the two sites changes after one step. The Lean statement for every carrier stays with Lean.
- Task: decide the second iterate of a deterministic `Bool` step. Comparison class: all four endomaps and both points. Cost: two applications of the step. The negation returns to the start. The constant `false` endomap repeats at the first iterate. The check lists every `Bool` step. It is not stated for another carrier.

OWE-07 remains a priced obligation. A supplied allocator, order, or active update stays a term. The dossier is `dag/derivations/08_spine/der_16118_anonymous_witness_step.md`. The Lean receipt is `dag/derivations/08_spine/evidence/lean_receipts/der_16118.json`.
