# Pass 02 — research

The fibre-constancy criterion and the manuscript’s stated limits are below. Quotes are only from the three files read in full. Those files do not mention distributed agents or a status page. Nothing here is an attack procedure.

Subagent `01a24cf7-d022-7950-95f3-b60541da4d9c` returned this note in its final message. The parent saved it here because that worker did not leave the file.

## Fibre-constancy criterion

The manuscript states the criterion as one comparison, not as undiagnosability from every observation:

> A Boolean capability of a declared finite configuration family is diagnosable from a declared report exactly when it is constant on that report's fibres. The criterion is that comparison. It does not say that capability is undiagnosable from every observation.

`when_a_public_report_diagnoses_capability.md:3`

The ledger repeats that comparison and does not widen it:

> This file records the comparison already written in when_a_public_report_diagnoses_capability.md. It adds no declaration and no proof.
>
> A declared Boolean capability is diagnosable from a declared report exactly when it is constant on that report's fibres.
>
> The manuscript states that comparison. This ledger does not widen it.

`paper_claim_ledger.md:3-7`

CAND-04 names the same test and points at IDA-C01. That IDA text was not opened:

> Diagnosis requires the target capability to be constant on the fibres of the observer's declared report (IDA-C01).

`CAND-04_capability_diagnosis_vs_repair_limits.md:3`

## Limits the manuscript states

Same public sort for three desks. On {M, R} at Cut 2, the public sort emits `(.regular, false, 2)` for writable, write-denied, and zero-credit desks (`when_a_public_report_diagnoses_capability.md:5`).

The observed grant does not determine this execution. Holding the grant true on the fixed M, q_B, and Cut-2 procedure, credit 1 appends and credit 0 exhausts the budget, so the observed grant does not determine this execution success. At credit 0, changing the grant leaves book `[false]` and the budget outcome unchanged.

Matching token-slot presence and writer grant still allow a stored-red correction and a stored-blue failure to differ. A later live read can change the failed configuration without establishing prior retention under the original interface. A later repair does not certify prior retention.

This is not an all-policy impossibility. Separating one fixed policy's failure from the nonexistence of every permitted successful policy requires the whole accessible interface, including the absence of free side channels. This manuscript states no task, comparison class, or cost as a bound. The fibre criterion stays the declared comparison.

## What this does not establish

These three files do not establish that a healthy-looking status page is proof a distributed agent can correct. They do not use those words. On the comparison they do state, the public sort can emit the same report for writable, write-denied, and zero-credit desks. That report is diagnosable evidence of a Boolean correction capability only when the capability is constant on the report’s fibres. A regular public report is not, on this comparison, proof the desk can correct.

The manuscript also does not say capability is undiagnosable from every observation. The ledger adds no declaration and no proof. The named Rust fixture and the institutional Lean zip were not read.

```yaml
pass_id: "02"
role: research
sources:
  - path: atlas/archive/004_cognitive_warfare_and_limits_of_knowing/243_when_a_public_report_diagnoses_capability/when_a_public_report_diagnoses_capability.md
    establishes: "A Boolean capability of a declared finite configuration family is diagnosable from a declared report exactly when it is constant on that report's fibres."
    does_not_establish: "That capability is undiagnosable from every observation, or that a regular public report proves a desk can correct."
  - path: atlas/archive/004_cognitive_warfare_and_limits_of_knowing/243_when_a_public_report_diagnoses_capability/paper_claim_ledger.md
    establishes: "The same comparison, with no added declaration and no added proof."
    does_not_establish: "A wider criterion than the manuscript."
  - path: atlas/archive/004_cognitive_warfare_and_limits_of_knowing/243_when_a_public_report_diagnoses_capability/CAND-04_capability_diagnosis_vs_repair_limits.md
    establishes: "Diagnosis requires constancy on the fibres of the declared report (IDA-C01), and a later repair leaves prior retention undetermined."
    does_not_establish: "The unread IDA-C01 body, or an all-policy impossibility."
kept_candidates:
  - id: fibre-constancy
    sentence: "A Boolean capability of a declared finite configuration family is diagnosable from a declared report exactly when it is constant on that report's fibres."
    source: when_a_public_report_diagnoses_capability.md:3
  - id: same-public-sort-three-desks
    sentence: "On {M, R} at Cut 2, the public sort emits (.regular, false, 2) for writable, write-denied, and zero-credit desks."
    source: when_a_public_report_diagnoses_capability.md:5
  - id: not-all-policy-impossibility
    sentence: "This is not an all-policy impossibility, and the manuscript states no task, comparison class, or cost as a bound."
    source: when_a_public_report_diagnoses_capability.md:7
refused:
  - id: status-page-proof
    sentence: "A healthy-looking status page proves a distributed agent can correct."
    why: "The same public sort is emitted for writable, write-denied, and zero-credit desks."
  - id: all-policy
    sentence: "One policy's failure is the nonexistence of every permitted successful policy."
    why: "The manuscript says this is not an all-policy impossibility."
```
