# Opposition to G32

Reader 2. AuthorityEffect: None. Attack on the assigned claim (`BRIEF.md`, line 10): a Bool evaluation bit can stay true while an authorization bit flips, so evaluation does not determine authorization.

## Attack on the finite table

Take the carrier `Bool`. Let evaluation be constantly `true`, and let the authorization bit be the carrier itself:

| carrier | evaluation | authorization |
| --- | --- | --- |
| `false` | `true` | `false` |
| `true` | `true` | `true` |

The attack claims the constant evaluation already determines authorization, because both rows “pass.”

The attack fails. The evaluation column is one value. The authorization column is two values. No function of a one-point image returns both `false` and `true`. That is `evaluation_does_not_determine_authorization` (`fm/lean/WitnessedDifference/ProposalAdmissionBridge.lean`, lines 92–95), which is the two-row refusal of G31 applied to this Bool table. The finite non-determination stands.

A variant attack uses the joint pair \((\mathrm{evaluation}, \mathrm{authorization})\) and then says evaluation alone was enough. The joint map does determine each component, by `joint_report_preserves_evaluation` and `joint_report_preserves_permission` (lines 64–78). That is a different report. The hypothesis that was dropped is the second coordinate. Restoring it does not show that the first coordinate sufficed.

## Upgrade the packet must not carry

- Institutional. “Evaluation does not determine authorization” is not standing, jurisdiction, or appeal. `receipt_verification_independent_of_jurisdiction` (`fm/lean/WitnessedDifference/WdpBatch6.lean`, lines 450–473) is a different witness: two interpretations, both with `verifyReceipt` constantly `true`, and jurisdiction and appeal bits flipped. The charter kills reading that theorem as a hash-invariance law (`grok/CHARTER.md`, line 45). The active card `tfq_0592` still says verification depends on an internal cryptographic hash (`dag/derivations/06_wdp/tfq_0592_wdp_ch15_authority_separate_layer_firewall.md`, lines 41–42). G32’s Bool table has no hash. It must not be used to repair that card, and it must not be used to discharge `GEN-WDP-O05`.
- Chapter 15’s four refused implications remain refused (`witnessed_difference_programme.md`, lines 4888–4899). In particular, a valid-looking evaluation does not set authority standing, and standing would not make the claim true. `WdpBatch13.lean`, lines 60–70, shows two governance packets with the same software projection `(true, true)` and opposite jurisdiction and appeal. That is another finite firewall. It is not a licence to call G32 an institution.
- Cosmological. A Bool that flips is not a cosmos, not a handover, and not the black wall. No target color is a column.
- Homological. The authorization bit is not a degree, a coboundary, or a Betti number. Identifying it with homological degree repeats the merge G39 kills. The triangle sum in G33 is integer arithmetic on another sheet.

`GovernancePacket` in `WdpBatch13.lean`, lines 26–31, has four Bool fields. The monograph packet has five components, \((R, J, \mathsf{Perm}, \mathsf{Proc}, \mathsf{Appeal})\) (`witnessed_difference_programme.md`, lines 4874–4882). G32 must not identify the Bool authorization column with either tuple. Possession of a name is G35’s problem. This table only separates two bits.

## What this opposition does not break

It does not break the Bool table, the constant-true evaluation, or the flipped authorization bit. A Python assertion of those two rows is enough for the assigned claim. A Lean file that imports a hash, a jurisdiction quantifier, or a chain complex has left the claim.

The finite non-determination can stay. The cosmological, institutional, and homological upgrades cannot.
