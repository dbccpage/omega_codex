# Pass 04 — research

This note extracts comparisons from the manuscript on matching warrant to mandate. The companion claim ledger records that same comparison and adds no declaration and no proof. The extracts below do not widen it.

## Unpaired counts do not fix readiness

For N named cases, A is the set with the required answer evidence and G the set with the applicable grant. A report may publish only the unpaired totals a = |A| and g = |G|. Readiness means membership in both sets. Arrival, a write, and a receipt of execution are not implicit in those totals.

The attainable readiness totals are exactly the integers from max(0, a + g − N) to min(a, g). Any integer t in that interval is realized by t cases in both sets, a − t in the answer set only, g − t in the grant set only, and N − a − g + t in neither. Nonnegativity of those four blocks is the manuscript’s reason that both ends are tight. The interval is a finite overlap bound in the partial-identification sense. It does not name a single ready count.

Returned on shared, exhaustive, disjoint dockets, the separate lower bounds add and the separate upper bounds add. Independent choices inside dockets attain every integer of the summed interval. Two four-case dockets with pairs (3, 3) and (1, 1) make the contrast concrete. Pooled totals still admit zero through four ready cases. The docket split forces at least two, and four is still possible. A grouping of receipts from different populations supplies no such bound until case alignment is established.

## Exact worst-case price of a lookup

The stated hypotheses are these. The auditor receives the named answer set A together with the grant count g. A lookup of one chosen case reveals its grant bit reliably. The register and both sets remain fixed during the audit. The auditor is deterministic and may adapt. Under those hypotheses, when 0 < g < N, the minimum worst-case number of lookups is min(a, N − a). When g is 0 or N, the overlap is known with zero lookups. The same formula is zero for an empty or full answer set.

The manuscript matches that number from both sides. The upper bound inspects the smaller of A and its complement, and subtracts confirmed grants from g when the inspected side is the complement. The lower bound is that any policy with fewer lookups leaves two fixed registers compatible with the entire transcript whose readiness differs by one. This note keeps the price and that gap. It does not restate how those two registers are filled in.

On disjoint dockets with known grant totals, the price applies per docket. Worst-case prices add after dockets with all grants or no grants are excluded. In the four-plus-four example, named answer sets give a combined price of two lookups, against four if only the pooled grant count survives. The gain and the tighter floor come from retaining the docket distinction.

## Separate records

The manuscript’s source studies distinguish an accessible answer, a justified answer, a permitted write, and a performed write. The extension asks how much the first two reported margins tell an auditor about warrant and permission at once. They identify an interval for simultaneous membership, not a performed write.

Observing every intersection member still cannot distinguish two runs with identical eligibility and different execution. To measure completed corrections, a case-linked transition record is an additional term. Whether a particular board retains stable identifiers across its two ledgers remains open. The manuscript reports a replay that enumerates grant placements and minimizes the lookup decision tree through six cases. That is a bounded counting check as stated there. This pass did not re-read the cited test, and the replay is not an alignment result.

The companion contrast between having access to an option and being able to decline it is the same kind of split: different entries in a decision record. It does not show that either entry was carried out.

## What this does not establish

This manuscript does not establish that a signature, a grant count, or a warranted answer is a performed check or an alignment proof. It never discusses signatures or alignment. A grant count leaves an interval of ready cases. A warranted answer is answer evidence. Neither is a receipt that a write was performed. Identical eligibility stays compatible with different execution until the transition record is one of the terms of the comparison. No procedure is given for forcing a lookup, a grant, or a write.

```yaml
pass_id: "04"
role: research
sources:
  - path: atlas/archive/004_cognitive_warfare_and_limits_of_knowing/230_matching_warrant_to_mandate/matching_warrant_to_mandate.md
    lines: "6-9"
    keeps: unpaired counts a and g; readiness interval; docket additivity only after case alignment
  - path: atlas/archive/004_cognitive_warfare_and_limits_of_knowing/230_matching_warrant_to_mandate/matching_warrant_to_mandate.md
    lines: "12-17"
    keeps: exact worst-case lookup price under the stated hypotheses
  - path: atlas/archive/004_cognitive_warfare_and_limits_of_knowing/230_matching_warrant_to_mandate/matching_warrant_to_mandate.md
    lines: "20-24"
    keeps: accessible answer, justified answer, permitted write, and performed write kept apart; intersection versus execution; open identifier question
  - path: atlas/archive/004_cognitive_warfare_and_limits_of_knowing/230_matching_warrant_to_mandate/paper_claim_ledger.md
    lines: "1-7"
    keeps: ledger adds no declaration and no proof
kept_candidates:
  - id: overlap_interval
    claim: Unpaired counts a and g do not fix readiness. Attainable joint membership is every integer from max(0, a+g-N) to min(a, g). Disjoint docket bounds add only once cases are aligned.
  - id: lookup_price
    claim: With named A, scalar g, a fixed register, a reliable grant bit, and a deterministic adaptive auditor, the minimum worst-case lookups are min(a, N-a) when 0 < g < N, and zero when g is 0 or N or A is empty or full.
  - id: record_separation
    claim: An accessible or justified answer, a permitted write, and a performed write are separate. Observing every intersection member still cannot distinguish identical eligibility from different execution. A case-linked transition record is a further term.
refused:
  - id: signature_grant_or_warranted_answer_as_proof
    reason: A signature, a grant count, or a warranted answer is not a performed check or an alignment proof. The manuscript does not discuss signatures or alignment.
  - id: reply_rule_and_forcing_procedures
    reason: The lower-bound way of filling the two registers is not restated. No procedure for forcing a lookup, a grant, or a write.
  - id: six_case_replay_as_execution
    reason: The cited replay through six cases was not re-read. It is not treated as a performed write or an alignment result. Stable identifiers across ledgers stay open.
  - id: admission_rename
    reason: The comparison is stated in terms. Existing names are not renamed.
```
