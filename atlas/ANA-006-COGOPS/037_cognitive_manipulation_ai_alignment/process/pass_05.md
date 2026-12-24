# Pass 05. Seven-desk prices and masked faults

Only two files were read: the stalled-correction note and its claim ledger. The ledger adds no declaration and does not widen the comparison. This pass keeps the price triple, the masked-fault agreement, and the empty-inbox warning. It states the model limits. It contains no attack procedure.

## Prices (7, 4, 3)

For seven desks, the exact worst-case prices of locating the first stop are seven questions in one round, four questions in two rounds, and three questions in three rounds. The claim ledger records that comparison in one sentence: batching changes the exact diagnosis cost from seven to four to three.

The note's setup is serial. Number the desks from 1 to k, for k at least 1, and keep each desk's enabled state fixed during the review. One valid record starts at intake. An enabled desk passes it on if it arrives. A disabled desk stops it. Let j be the first stop, or k + 1 if the record reaches the end. A truthful passage receipt at desk i returns one exactly when i < j. No receipt is free at the start, including the final receipt. Questions are non-destructive and cost one each. In a round, every desk to be asked is chosen before that round's answers arrive. The next round may depend on those answers.

Split a worst-case budget b across r rounds into r nonnegative integers, as evenly as possible. The product of one plus each part is the largest number of ordered stop positions that budget can distinguish. The exact budget is the first b for which the product reaches k + 1. For seven desks, k + 1 is eight, so a fully healthy pass is one of the positions being separated. The note says the same argument covers that healthy pass.

In one round, adjacent stops j and j + 1 agree at every tap except j, so all seven taps are necessary. In two rounds, three questions have capacity 2 times 3, which is 6, short of eight, and four questions suffice. In three rounds, ordinary bisection attains eight positions in three questions. The count is of individual answers, even when several arrive in one batch. It prices the first stop only.

## Receipts cannot reveal the masked fault

The claim ledger states that passage receipts alone cannot reveal masked faults. The manuscript's argument is specific. Two configurations which both stop at desk 1 and differ only at desk 7 agree on every passage receipt. A receipt at desk i is one only when i is strictly before the first stop. After a stop at desk 1, the enabled or disabled state of desk 7 does not change any receipt. Every passage answer can therefore leave that later disabled desk invisible. The prices above locate the first stop. They do not identify the full enabled-state vector.

The note separates those targets. Suppose every passage result is already known, and a separate authorized local status check can inspect one desk whether or not the record arrived. On a run stopped at j, exactly k minus j further checks are necessary and sufficient in the worst case. Each suffix bit can vary independently, and every earlier bit is already determined. This pass keeps that bound and does not describe a check.

## Empty inbox

Counting a downstream desk's empty inbox as evidence that the desk itself is disabled can prescribe a needless repair. In this model an earlier stop already leaves every later inbox empty. The empty inbox follows from non-arrival. It does not show that the downstream desk is disabled. Treating emptiness as disablement can mark a desk for repair when the masked state may still be enabled.

## Limits

The serial model has immutable gates and truthful replies. Omissions, branching routes, and actions that alter the desks need further work. The prices and the agreement result are not claims about those further cases.

This is not a population frequency. The figures 7, 4, and 3 are worst-case question counts for ordered stop positions under the budget rule above. They do not estimate how often a stall occurs, or how often a desk is disabled. This is not an intent claim. A stop, a masked suffix bit, and an empty inbox are states in the model. The comparison does not attribute purpose, motive, or a plan to a desk, a reviewer, or an institution.

The source names Institutional Darkening, an institutional-correction case, an active-diagnosis paper, and a finite-check test path. Those citations were not opened for this pass. None of their mechanisms or procedures are used here.

```yaml
pass_id: "05"
role: research
sources:
  - id: stalled-correction
    path: atlas/archive/004_cognitive_warfare_and_limits_of_knowing/019_locating_a_stalled_correction/locating_a_stalled_correction.md
    lines: "1-19"
    read: whole
  - id: claim-ledger
    path: atlas/archive/004_cognitive_warfare_and_limits_of_knowing/019_locating_a_stalled_correction/paper_claim_ledger.md
    lines: "1-7"
    read: whole
kept_candidates:
  - id: prices-7-4-3
    statement: "For seven serial desks, the exact worst-case prices of locating the first stop are 7 questions in one round, 4 in two rounds, and 3 in three rounds, among eight ordered positions including a fully healthy pass."
  - id: receipts-mask-desk-7
    statement: "Passage receipts alone cannot reveal masked faults. Two configurations that both stop at desk 1 and differ only at desk 7 agree on every passage receipt."
  - id: empty-inbox-needless-repair
    statement: "Counting a downstream empty inbox as evidence that the desk is disabled can prescribe a needless repair."
  - id: model-limits
    statement: "Immutable gates and truthful replies only. Omissions, branching routes, and actions that alter desks need further work. Not a population frequency and not an intent claim."
refused:
  - id: attack-procedures
    reason: "No attack, probing schedule, status-check method, or repair procedure is stated. The note's two-round tap illustration is not repeated."
  - id: population-frequency
    reason: "The prices 7, 4, and 3 are worst-case question counts, not frequencies of stalls or disabled desks."
  - id: intent
    reason: "A stop, a masked suffix bit, and an empty inbox are not read as purpose, motive, or a plan."
  - id: beyond-serial-model
    reason: "Omissions, branching routes, and actions that alter desks are named only as further work."
  - id: unread-citations
    reason: "Institutional Darkening, the correction-case note, the active-diagnosis paper, and the finite-check test were named in the source and not opened. Their mechanisms are not imported."
```