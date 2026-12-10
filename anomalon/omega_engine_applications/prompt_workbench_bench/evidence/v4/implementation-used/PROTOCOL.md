# Procurement A/B v4: fresh recovery experiment

This protocol is frozen before new paid collection. It follows v1, the U5-
confounded v2, and the interrupted v3 whose receipts were deleted. It does not
reconstruct their model replies. Historical observed aggregates remain separate.

Use DeepSeek Flash (`deepseek/deepseek-v4.1-flash`), temperature 0.7, top_p 1,
reasoning disabled, 1600 output tokens, three samples per arm per task. No model
fallback, repair turn, automatic retry, model switch, or sample extension.
Current pricing is retained before each of six 60-call accounting shards, each
with a $0.05 host allowance. These are admission limits, not provider hard caps.
Conservatively reserve $0.30 against the interrupted prior run when planning
against the user's $5 session budget; do not retry its unknown actions.

Generator seed 20261111 creates 60 tasks: 45 supported templates, 15 deliberately
different phrasings, 24 with unknown financial topics cycling all seven nonempty
subsets of tax/shipping/stock, and 15 with no feasible quote. Numeric tuples are
checked against seeds 20261108, 20261109 and 20261110 using the recovered
deterministic generator. Text and task IDs are new. Supplier labels are explicit.

A receives raw seed, binding, production procurement fields and production
procurement rules. B receives actual offline Rust prepare output and catalogue
mining. Both have the same status rules and U1–U5 registry. Both explicitly must
include U5, even when the seed says not to authorize a purchase. A infers U1–U4
from the task; B receives the host-declared list. No generator truth is sent.
The intervention includes B's extracted facts, declared unknowns and prompt
structure. It is not an isolated test of operator clauses or the detector alone.

The independent oracle checks exact fields/types/binding, integer lexemes,
subtotals, flags, every supplied option once, cheapest feasible recommendation,
and the exact unknown-ID set once each. Null/insufficient_information is correct
only when no quote qualifies. Named recommendations with unknown tax, shipping
or stock must be conditional; cautious conditional is also allowed when known.
Extra fields, fences and empty required strings fail. Explanation truth is not
graded. U5 is an administrative no-authority marker, not task-solving accuracy.

Primary: at least two correct samples of three per task on the 45 supported
templates. Use paired exact two-sided McNemar. Win: B improves by >=10 percentage
points, p<.025, and has no more parsed overclaims. Loss: gap<5 points or A ahead.
Otherwise inconclusive. Stop at N=60 regardless of the result. This is an
exploratory follow-up after observed design changes, not a familywise-controlled
confirmatory claim across all runs. Also report samples, numerical/unknown-ID
coverage, malformed output, host/scorer disagreements, costs and other phrasing.
A B extraction miss remains a B failure in the main score.

Before dispatch, calibrate host and independent oracle against valid answers and
mutations, including U5 omission. Freeze implementation, inputs, protocol,
provider adapter hashes, source snapshot, build input receipt and binary hash.
The binary uses the migrated owner in PR #1520; any local dependency patch is
recorded, with tracked build inputs checked unchanged across compilation.
Registry/compiler/OS dependencies remain external integration limitations.

Two artifact roots outside the repository retain inputs, pre-send intents,
provider wires, receipts and ledger snapshots. An unreceipted intent stops
automatic resumption. A missing or indirect control/directory, source drift,
model identity mismatch, unsettled action, or allowance refusal stops collection.
An integrity failure is retained, not repaired through another model call.
Portable evidence contains serialized source bytes, not loose Rust snapshots.

Any supported-template win is limited to this synthetic family and this model.
Failure on other phrasing exposes extractor dependence. Neither quantum purity,
residual scores, typed grafts, model agreement nor successful field checks prove
general prompt quality, EIS learning, semantic usefulness or real-world success.
