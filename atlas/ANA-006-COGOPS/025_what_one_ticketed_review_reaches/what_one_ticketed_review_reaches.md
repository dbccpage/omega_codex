# What one ticketed review reaches, and when its append is sound

On the declared 288-case grid with the ticket delivered, one review reaches six dispositions. An undelivered ticket returns `NotReviewed`. A delivered agreement still returns `Agrees`. A tab-and-lane packet carried from the second cut lets the third-cut retry append on $M$ and agree on $R$ at one archive read in total. Where an append occurs under the stated honest-work terms, the delivered $q_B$ answer is true, the writer has a grant, and the final book is `[false, true]`.

## The grid

The grid is 3 bands × 2 questions × 3 cuts × 2 credits × 2 ports × 2 grants × 2 archive-presence flags, all with the ticket delivered. `execute_review` reaches `Append` 28, `WriteDenied` 28, `BudgetExhausted` 64, `MissingArchiveRow` 32, `Mixed` 8, and `Agrees` 128. Those six counts sum to 288.

The wider disposition enum also holds `NotReviewed`, `BrokenCorrespondence`, `AccessDenied`, and `Conflict`. The undelivered-ticket repair is the `NotReviewed` return. The review-revision file returned `Agrees` for that input. This manuscript records the repaired return.

## The retry and the append

Under honest acquisition, attempt 1 on $q_B$ with incumbent `[false]`, credit 1, and the tab port spends one archive read. Sort plus tab separates $M$ from $R$. The handoff to the sealed cut collapses the desk's own evidence. With the tab-and-lane packet still carried, the retry appends on $M$ and agrees on $R$ at no further archive read, so the trace charges one read in total. Erasing that packet, and keeping the attempt-1 note out of the retrying desk, yields `BudgetExhausted` on book `[false]` for both.

`blind_append_receipt_sound` assumes honest work at the supplied cut, initial book `[false]`, a present archive row for the actual band and its matching digest, and the matching protected root. Cut, credit, grant, port, packet, prior read count, and the carry-on-denial flag are parameters. If that review appends, $q_B$ of the actual band is true, the writer has a grant, and the final book is `[false, true]`.

Accepted token fields match the expected key and the pinned digest. The tag uses the token's supplied cut. The verifier has no independently expected cut.

## Left out

Agreement of the Lean and Rust traces on these fixtures is finite conformance. A source-bound refinement is not claimed. No all-policy impossibility is claimed. Cryptographic unforgeability, freshness, an authentication protocol, and composition of token verification with the retry remain open. The older copy-count handoff fixture does not execute a longitudinal sequence of challenges. The observation windows for capable and erased desks are a separate manuscript.

[Institutional Darkening, §4-§5 and §9](../../../../../experiments/007_institutional_darkening/paper.md) · [IDA-O01, IDA-O02, IDA-O07, IDA-O11, IDA-D03, IDA-S01](../../../../../experiments/007_institutional_darkening/paper_claim_ledger.md) · [Institutional machine](../../../../../experiments/007_institutional_darkening/lean4/InstitutionalCorrectionModel.lean)

## Supporting material

[Issuance and carried retry](CAND-01_institutional_issuance_and_carried_retry.md).
