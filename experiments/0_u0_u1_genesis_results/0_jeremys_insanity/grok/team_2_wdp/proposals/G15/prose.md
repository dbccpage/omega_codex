# G15 — two constant Bool verifiers

AuthorityEffect: None. This note checks one Boolean split. It does not grant standing, appeal, or a mandate to execute anything.

The parties share the structure `GovernanceInterpretation` and the two inhabitants `modelWithStanding` and `modelWithoutStanding` at `fm/lean/WitnessedDifference/WdpBatch6.lean`, lines 453–466, and the theorem `receipt_verification_independent_of_jurisdiction` at lines 468–473. This reader opened those lines. Each inhabitant has three fields: `verifyReceipt`, `externalJurisdiction`, and `appealStanding`, each a function from `Nat` to `Bool`.

On both inhabitants, `verifyReceipt` is the constant function `true`. On the first, jurisdiction and appeal are the constant function `true`. On the second, both are the constant function `false`. For every `r : Nat` the theorem says all four of the following: both receipt checks are `true`, the jurisdiction bits differ, and the appeal bits differ.

The `Nat` argument is ignored. Nothing in the opened lines is a digest, a hash, a byte string, or a second argument of the verifier. Jurisdiction is not an input to `verifyReceipt`. The theorem is two constant Bool verifiers. It is not a hash lemma.

The comment at lines 450–452 calls this an authorization-firewall non-implication and names `GEN-WDP-O05`. The finite split does not discharge that obligation. `documentation/grok_passes/grok_passes_5_plus_results.md`, line 26, records the same boundary: the active-card hash sentence is not this theorem. This packet does not edit that card.

What the check does not support:

- A law `Verify(R, J1) = Verify(R, J2)` for a cryptographic digest. There is no `R` and there is no `J` in the verifier.
- A schema quantified over every `GovernanceInterpretation`. A verifier that copies the jurisdiction bit is a different inhabitant, and on that inhabitant the receipt bit moves with the jurisdiction bit.
- Equality of appeal standing. The opened pair makes the appeal bits differ.
- Institutional jurisdiction, appeal standing as a grant, or a CODA, Prime, DDC, or PFP execution mandate. Both verifiers returning `true` is a Boolean fact about two functions. It is not a grant between parties.
