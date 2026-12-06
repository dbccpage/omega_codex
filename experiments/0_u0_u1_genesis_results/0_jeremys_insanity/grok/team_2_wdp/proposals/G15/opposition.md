# Opposition to G15

Reader 2. This witness is not the affine classifier. The two readings that misstate `TFQ-0581` also break G15 if they are carried across, and the hash reading breaks it directly.

## Far-exterior abstention is the wrong theorem

`receipt_verification_independent_of_jurisdiction` at `fm/lean/WitnessedDifference/WdpBatch6.lean:468-473` says that for every `r : Nat`, both `verifyReceipt` functions are `true`, and the jurisdiction bits differ, and the appeal bits differ. The two models are constant functions at lines 458–466. There is no measurement `y`, no `eps`, and no third verdict.

Under `c0 + 2*eps < c1` the Int classifier decides the far exterior. That fact is about `classifyThickenedAffine`. Importing it here as an abstain, or as a refusal to decide the far exterior, puts `ABSTAIN_NO_RULE` into a theorem whose conclusions are four `Bool` facts. Both verifiers are `true` on every `r`, including any `r` someone might call exterior. A constant-true function does not abstain.

G15 breaks if its statement contains an abstain branch, a center, or a separation hypothesis. Those terms are not supplied.

## This is not a rational-carrier theorem

The structure at lines 453–456 is three maps `Nat → Bool`: receipt verification, external jurisdiction, and appeal standing. The classifier that is not a rational-carrier theorem is a different definition, typed at `Int`, with Rat twins elsewhere. Calling the firewall witness a rational-carrier theorem identifies a `Bool` pair with `classifyThickenedAffine`. No field of `GovernanceInterpretation` is `Rat` or `Int`.

The attack lands. G15 falls if it is rewritten as the Int or Rat classifier. It stands only as the constant-true pair with differing jurisdiction and appeal bits.

## The hash reading fails on the same lines

The active card `tfq_0570_wdp_bridge_o05_authorization_firewall.md:43` states `Verify(R, J1) = Verify(R, J2)` for a cryptographic digest. The theorem has no hash, no payload, and no jurisdiction argument. Both verifiers ignore their input. Inequality of the jurisdiction bits is part of the conclusion, not a digest check.

A packet that proves hash invariance has left G15. Two constant-true verifiers do not establish that reading, and they do not close `GEN-WDP-O05`. The lines that would have to mention a digest do not mention one.
