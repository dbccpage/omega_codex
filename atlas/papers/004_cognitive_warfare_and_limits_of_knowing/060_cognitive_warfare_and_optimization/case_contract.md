# Proposed curated case contract

This is a definition for a reviewed overlay, not a replacement dataset schema or
an enabled runtime API. First implement six synthetic failure/control pairs; do
not add severity, Phi or efficacy numbers without an estimator and evidence.

| Field | Required meaning |
|---|---|
| `case_id`, `version`, `supersedes` | Stable local identity and explicit revision history; no universal registry required |
| `source_refs` | Source file hash, line, UID, body hash and supplied/primary-source attribution; retain conflicting variants |
| `claim`, `claim_class`, `evidence_refs` | Separate imported assertion, hypothesis, conditional theorem, synthetic result, empirical result and normative choice; claim-specific citations and assumptions |
| `target`, `presentation`, `correspondence` | Entity composition, relevant query, accessible observations, admitted model family and partial mappings; distinguish reality from admitted compatibility |
| `mechanism`, `intervention`, `alternative_explanations` | Explicit state transition/failure, how a synthetic fixture instantiates it, and accidental or benign alternatives |
| `control`, `oracle`, `expected_failure` | Matched clean case, independent adjudicator, observable wrong/correct/underdetermined/unevaluated outcomes; abstention is scored separately |
| `dependencies` | Exact source, snapshot, units, adapter, model, checker and policy versions; changed dependencies invalidate reuse until re-evaluation |
| `resources` | Acquisition, verification, compute, storage, communication and recovery separately; measured clock versus count versus stipulated price and who pays |
| `defense`, `residual_failure`, `falsifier` | Concrete checked behavior, remaining ways it fails and what would disconfirm the mitigation claim |
| `evaluation` | Split-family ID, independent truth sidecar, trials, raw outcomes, refusal reasons and missing measurements; no invented zero for missing data |
| `obligation`, `authorization` | Evidential verdict independent of open/discharged/failed/waived obligation and local mandate; inspection alone grants no authority |
| `use_scope` | Synthetic engineering, attributed research or consented pedagogy; record allowed tools/data and scope of participant agreement |

An illustrative starting pair is **borrowed-authority check spoofing**: a fixture
contains a real result for snapshot A, while a packet claims it authorizes an action
on snapshot B. The control contains a matching checked result but no mandate.
Both require explicit independent checking and authorization evaluation. Passing
tests about A never settles B; a valid finding alone never grants action authority.
This pair is a proposed experiment, not a newly executed result.

The first six pairs cover borrowed authority, impressive but vacuous checks,
correlated testimony, order-sensitive updates, budget exhaustion, and recovery of
obsolete state. Each needs an equal-difficulty benign control, a hidden independent
oracle, finite budgets and concrete expected outcomes before admission to a benchmark.
Threat labels are search aids; they never substitute for these fields.

Training/test separation must group provenance families, actor/source aliases,
template variants and equivalent worlds before splitting. A mutated wording of the
same underlying case is not an independent held-out test. Reserve additional unseen
mechanism families for transfer evaluation and report the changed task distribution.
