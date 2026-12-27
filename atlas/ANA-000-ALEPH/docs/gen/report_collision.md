# Can the record tell you how many times you tried?

Put a card marked 0 into a box. Offer the same card a second time. Under a rule that silently ignores a repeated label, the box contains `[0]` after either history. Hand the closed record to someone who must say whether you tried once or twice. What answer can they give that works for both?

| History | Silent record | Record with a refusal counter |
| --- | --- | --- |
| Offer 0 | data `[0]`, tags `[]`, refusals 0 | data `[0]`, tags `[]`, refusals 0 |
| Offer 0, then 0 again | data `[0]`, tags `[]`, refusals 0 | data `[0]`, tags `[]`, refusals 1 |

Both histories produce exactly the same complete silent state. A function of that state must return the same answer both times. The history lengths differ, so the state cannot determine history length for every history. The counter rule supplies a different record. It distinguishes these **two** histories. To run this example in Lean, look at `silent_cannot_count` and `counted_pair_has_decoder`.

## Move the window

Draw six positions in a chain, numbered 0 through 5, with an arrow from each position to its successor. Put a tag on positions 1 through 5. A local report contains three bits: whether the position is tagged, whether an arrow enters it, and whether an arrow leaves it. Cover the labels and slide a window of width three along the chain.

| Window centered at | Reports visible from left to right |
| --- | --- |
| 1 | (no, no, yes) · (yes, yes, yes) · (yes, yes, yes) |
| 2 | (yes, yes, yes) · (yes, yes, yes) · (yes, yes, yes) |
| 3 | (yes, yes, yes) · (yes, yes, yes) · (yes, yes, yes) |
| 4 | (yes, yes, yes) · (yes, yes, yes) · (yes, yes, no) |

Centers 2 and 3 give the same report. Even someone who knows the chain and the reporting rule cannot recover both center labels by applying one function to that report. The frozen generator’s neighbor-based `profile2` also merges this pair. The two profiles have different types. The agreement here concerns their verdict on which positions they merge.

For a chain numbered 0 through `n`, the general radius-`d` profile reads `2d + 1` local reports. A position is **deep** when `d < i` and `i + d < n`. Two distinct deep positions exist exactly when `2d + 3 ≤ n`. Each reports the same list of interior triples. On that bound no function from the profile to a position can recover every represented position. Other kinds of collision below the bound require their own analysis.

## What extra information buys

In the maintained mirror example, the same four accessible comparison bits fit two assignments of referents. One assignment gives both presentations the same referent, the other gives them different referents. The identity question has opposite answers in those two cases.

| What you supply | What follows |
| --- | --- |
| Equal reports and different required answers | No deterministic decoder of the report can answer correctly on both. This direction uses no equality decision. |
| Two cases, different reports, and decidable equality on the report type | Compare the received report with the first case’s report. That test decodes the two cases. |
| A function through which the task is known to factor | Equal reports give equal task outputs. The factorization itself is supplied. |

The open Paper 0 record asks for more than one of these finite examples. It retains the supplied factorization and valid bit, and leaves the Primitive Difference walk’s connection to Paper 0 open. [Authorization record](../../../../dag/derivations/04_authorization/tfq_0332_hold_the_paper_0_report_erasure_boundary_as_a_supplied_factorization_and_leave.md)

**Teach-back.** What did the counter add to the record? Which two windows would you present to disprove a proposed decoder? Does a mathematical decoder tell you how anyone obtained its input?

Maintained proof (`../../../../lean4/OmegaCodexEschaton/ReportCollision.lean`, historical path, not in current tree) · Frozen models (`../../../../lean4/OmegaCodexEschaton/ReportCollisionCompat.lean`, historical path, not in current tree) · Native audit (`primitives__omega_codex_eschaton__verification__report_collision.json`, historical path, not in current tree) · Comparison audit (`primitives__omega_codex_eschaton__verification__report_collision_compat.json`, historical path, not in current tree)
