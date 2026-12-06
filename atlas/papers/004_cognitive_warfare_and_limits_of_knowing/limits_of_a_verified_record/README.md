# What a verified record can establish

The ledger, report, and trajectory examples ask three different questions about completeness. Each answer depends on what survives in the record.

## An internal check cannot finish the ledger

An internal validity check cannot self-certify completeness: every prefix of a verified ledger still verifies, so the check cannot tell the full ledger from a withheld suffix. In the toy digest both the two-entry ledger and its one-entry prefix verify, while an external tip of 20 accepts only the full ledger. [S1](../known_unknowns_survey/FINDINGS.md#claim-0-retained)

## Equal reports do not recover the task, and the loss is not lasting privacy

If reports agree and the task answers differ, no function of the report equals the task on every state. That is not indefinite privacy: under swap the hidden coordinate is the next report, and no report-level map intertwines that update. [S2](../known_unknowns_survey/FINDINGS.md#claim-1-retained)

## A finite report carrier does not bound every history

There is no infinite strictly improving trajectory whose report-grounded dominance is invariant under report equality and whose reports lie in one fixed finite carrier. A finite alphabet does not bound the number of complete histories—every length has a Bool word—and an infinite increasing trajectory on one constant report exists when dominance is not report-grounded. [S3](../known_unknowns_survey/FINDINGS.md#claim-3-retained)

## Evidence and scope

This reading edition draws on the November 29 survey. Each source number links to the corresponding researcher evidence and verifier decision. The survey performed a document review. Its [original report](../known_unknowns_survey/REPORT.md) records the limits of that review.
