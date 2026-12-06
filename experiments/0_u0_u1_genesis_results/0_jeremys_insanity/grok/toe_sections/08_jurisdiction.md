# 8. Jurisdiction

AuthorityEffect: None. This section records the Team 2 KEEP for G15. It states no theorem of its own. It does not grant standing, appeal, or an execution mandate, and it does not discharge `GEN-WDP-O05`.

## Statement

G15 is two constant-true verifiers whose jurisdiction bits differ and whose appeal bits differ. It is not a hash lemma.

The parties share two inhabitants of `GovernanceInterpretation` at `fm/lean/WitnessedDifference/WdpBatch6.lean`, lines 453–466. Each inhabitant has three maps from `Nat` to `Bool`: `verifyReceipt`, `externalJurisdiction`, and `appealStanding`.

- `modelWithStanding` sets all three maps to the constant function `true`.
- `modelWithoutStanding` sets `verifyReceipt` to the constant function `true`, and sets jurisdiction and appeal to the constant function `false`.

For every `r : Nat`, `receipt_verification_independent_of_jurisdiction` at lines 468–473 says all four of the following: both receipt checks are `true`, the jurisdiction bits differ, and the appeal bits differ. Both verifiers ignore `r`. The statement has no hash, no payload, and no jurisdiction argument.

The comment at lines 450–452 calls this split an authorization-firewall non-implication and names `GEN-WDP-O05`. The finite split does not close that row.

## Holds on

The only term is that the two interpretations are these six constant functions. The check is one `r` at a time, and the six values do not depend on which `r` was supplied. Kernel axioms are not terms. This section does not supply `propext`, `Classical.choice`, or `Quot.sound`.

## What was kept

Team 2 keeps G15 as that pair and not as a hash lemma (`experiments/0_u0_u1_genesis_results/0_jeremys_insanity/grok/team_2_wdp/TEAM_VERDICT.md`, line 14). The filed restatement is `two_verifier_jurisdiction_split` in `grok/team_2_wdp/proposals/G15/Witness.lean`, lines 28–43, namespace `GrokCosmos`, with `autoImplicit` off and no import of the estate module. `example.py` asserts both verifiers true and both bit splits for `r` in `(0, 1, 7, 100)`. The verdict records that this script exited 0. `lake` was not run for that close. The filed Lean file contains neither `sorry` nor `Classical.choice`. Those are facts about the packet on disk. They are not a further theorem.

## Countermodel

countermodel: a third interpretation defined by `verify(r) = jurisdiction(r)`, with `jurisdiction(r) = false` and `appeal(r) = false` for every `r`, paired with the constant-true standing inhabitant. Then one receipt check is `true` and the other is `false`, and the jurisdiction bits differ. Nothing in that pair is a digest. Changing `r` does not change the six constant functions, so `r` is not a hashed receipt. The filed Lean statement does not contain this third map, and this section does not add it (`grok/team_2_wdp/proposals/G15/math.md`).

obstructs: the inference from this one pair to a schema "for any interpretation, a true receipt check is independent of the jurisdiction bit," and the reading of the named theorem as the hash-invariance sentence `Verify(R, J1) = Verify(R, J2)`. The agreement is a fact about two named inhabitants. Appeal is not held fixed: the same pair makes the appeal bits differ.

The active card states that hash sentence at `dag/derivations/06_wdp/tfq_0570_wdp_bridge_o05_authorization_firewall.md`, line 43. `documentation/grok_passes/grok_passes_5_plus_results.md`, line 26, records that the theorem has no hash and no jurisdiction argument. This section does not edit that card.

The same packet refuses an abstain branch, a center, a separation hypothesis, and a retarget onto `classifyThickenedAffine`. No field of `GovernanceInterpretation` is `Rat` or `Int`. A constant-true function does not abstain. The opposition records that G15 falls if it is rewritten as that classifier, and that it stands only as the constant-true pair with differing jurisdiction and appeal bits (`grok/team_2_wdp/proposals/G15/opposition.md`).

## Excluded

Both verifiers returning `true` is a Boolean fact about two functions. It is not institutional jurisdiction, not appeal standing as a grant, and not a CODA, Prime, DDC, or PFP execution. `GEN-WDP-O05` remains the open governance row at `atlas/archive/001_witnessed_difference_programme/docs/04_roadmap_and_gaps/genesis_bridge_register.md`, line 91: a typed decision, a replay receipt, and a source hash do not create recognized standing, physical truth, or appeal rights. This draft does not discharge that row.
