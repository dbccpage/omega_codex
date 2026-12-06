# G32 — evaluation does not determine authorization

AuthorityEffect: None. This packet does not supersede a DAG row.

The parties share two Bool columns on the carrier `{false, true}`. The evaluation column is `true` on both rows. The authorization column is the carrier element itself, so it is `false` on the first row and `true` on the second. "Determines" means a total function of the evaluation bit alone recovers the authorization bit on every row.

| carrier | evaluation | authorization |
| --- | --- | --- |
| false | true | false |
| true | true | true |

The parties can check that the evaluation bit stays `true` while the authorization bit flips, and that no function of that single `true` returns both `false` and `true`. Evaluation and authorization are separate columns. A passed evaluation is evidence only for the question that column asks.

This check does not support the claim that no stored record can carry an authorization bit. The pair `(evaluation, authorization)` still has a projection onto the authorization column. It does not support the claim that an evaluation bit never agrees with an authorization bit: the identity report, where evaluation copies the carrier, does determine authorization. It does not support a hash law, a jurisdiction law, standing, appeal, or a CODA, Prime, or DDC execution. It does not discharge `GEN-WDP-O05`.

Neighbor, not this statement: `fm/lean/WitnessedDifference/ProposalAdmissionBridge.lean:92-95` is the constant-true evaluation against the identity decision, and lines 64–70 show the joint pair preserves the permission coordinate by projection. The separation of a passed check from permission is the inventory sentence at `documentation/grok_passes/grok_passes_5_plus_results.md:43`.
