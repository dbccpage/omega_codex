# V6: decision-last schema guidance reduces malformed JSON

The revised Workbench reduced strict parse failures from **19/180 to 1/180**
against the exact v5 Workbench on matched fresh tasks. It requests completed
options and unresolved items before one final recommendation, a short explanation,
and each key once. A valid JSON Schema replaces the pseudo-JSON field guide.
The user prompt now asks for the completed result rather than the contract.
The same guidance reaches compiled, portable and PFP-wire prompts; no provider
schema decoder, sanitizer, repair call or relaxed parser was introduced.

| Fresh matched arm | Parse failures / 180 | All three clean / 60 | Majority-correct / 60 | Correct samples / 180 |
|---|---:|---:|---:|---:|
| A: strong plain prompt | 1 | 59 | 57 | 158 |
| B: exact v5 Workbench | 19 | 44 | 44 | 127 |
| C: revised Workbench | 1 | 59 | 60 | 179 |

The frozen primary endpoint pairs tasks where all three responses pass the
unchanged strict object parser. C improved by 25 percentage points over B:
16 C-only versus one B-only clean task, exact two-sided McNemar
**p=0.000274658203125**. The factual-accuracy guard passed. The protocol therefore
labels the result FORMAT_GAIN. This is an exploratory result on this finite
synthetic family and model, not a general quality certification.

Secondary factual accuracy was C 60/60 versus B 44/60 (p=0.000030517578125) and
A 57/60 (p=0.25). The small difference from plain A does not establish superiority
over plain prompts. These secondary comparisons have no familywise correction.
C scored 30/30 supported and 30/30 unfamiliar tasks by majority; B scored 22/30
in each stratum and A 28/30 and 29/30. Explanation truth/usefulness was not graded.

## What the investigation found

The read-only [historical audit](validation/v6-malformed-audit.json) found v5 B's
20 failures consisted of 13 cases where fields intended for the top level were
nested inside an unclosed recommendation, two punctuation failures near the
explanation, and five duplicate decision-key failures. V4 B had ten misnesting
cases, one punctuation failure and one duplicate-key failure. Some duplicate
keys accompanied a changed supplier/status after the answer had already begun.
These are concrete structural observations, not proof of an internal mechanism.

The old field guide requested recommendation first while the task required
calculations before choosing. The new bundle aligns output order with that work,
asks for the final decision once, supplies an actual schema, and keeps the
explanation brief. It changes these together; this experiment does not isolate
which component caused the gain.

All 179 parseable C replies used the requested field order; no A/B reply used
that order. Median explanation lengths among parseable replies were A 398,
B 543 and C 213 characters. B had 18 syntax failures and one duplicate key; A and
C each had one syntax failure. These are post-hoc descriptive measurements.

The residual C failure, `format-v6-p053-C-0`, still omitted the recommendation's
closing brace before requested_authority. Its original reply/wire are retained
and the checker rejected it. Formatting instructions remain fallible. All 540
finish reasons were stop; largest reported outputs were A 703, B 855 and C 534
under the 1600-token cap. All usage records reported zero reasoning tokens.
These observations do not support token-limit truncation as this run's cause.

The independent factual grade and strict_json function bodies are byte-identical
to v5, as is the Rust checker source. All 34 original malformed v4/v5 replies
remain rejected without repair. Supported B/C host checks agree with the oracle
on all 90 samples per arm. Unfamiliar domain checks remain unavailable, with zero
fallback host acceptances, even when the independent synthetic oracle finds an
answer correct. Parsed overclaim flags were A 13, B 12 and C zero; these are not
a semantic safety audit.

## Custody, source and costs

V4 and v5 capsules, protocols and reports are unchanged. V6 uses generator seed
20261113, disjoint text/numeric tuples, 30 supported and 30 unfamiliar tasks,
with three independently dispatched samples per arm. A/B were prepared using the
retained exact v5 binary; C used the actual review-branch Rust tree after merged
interface changes. All 60 participant payload triples matched the preliminary
formatting preparation exactly after that integration check.

The [protocol](protocol_v6.md), source, judge hashes, inputs and decoding settings
were frozen before paid dispatch in pushed checkpoint
[29f68ef34c91](https://github.com/dbccpage/anomalon/commit/29f68ef34c91ce723ecb625a255d6756cfe20bb1).
The [preflight receipt](validation/v6-preflight.json) pins manifest SHA-256
`4083b0ab58b657b8b26fb223453c9abefd12d655096dfc733dba35285da64a41`.
C's compiled Rust tree is f7d24539d4a02e008418115c267a6cfee309fc9d, with no dirty
Rust patch and 5658 scoped inputs unchanged across compilation. Its retained
binary SHA-256 is `53819a915c7cd767f65e6ecd7f5a8727588e21b637c47268c808429714b6f7fd`.
Earlier zero-call preflight folders are retained; no interrupted paid action was
retried. The current shared checkout's branch/index and historical WIP were kept.

All 540 calls settled under requested `deepseek/deepseek-v4.1-flash` identity.
Provider-reported costs were A $0.045835522, B $0.046220732, C $0.036179122:
**$0.128235376 total**. Per-call rounded ledger charges total 128,509 micro-USD
($0.128509), within nine $0.05 host allowances. These are admission limits, not
provider hard caps or independent billing verification. There were no model
switches, repairs, automatic retries or sample extensions.

[evidence/v6](evidence/v6) retains all 540 replies/wires, source and implementation
snapshots, prices, independent scores and accounting exports. Every reply/wire
pair and all nine accounting states agree with the outside-checkout mirror;
a third sealed external copy is retained. The [integrity receipt](validation/v6-integrity.json)
replays inventories, hashes, bindings, model identity, the full score and rounded
accounting. Replay trusts the pinned verifier code; hashes are custody checks,
not provider signatures or an injection-security certificate.

Validation passed 142 Rust tests on the review branch, 709 calibration responses
including 60 schema-validated golden answers, ten maintained Python cases, all
v4/v5/v6 archived suites in isolated copied processes, and 45 frontend cases.
Archived cases are repeated version checks, not new model trials. All three
capsules replay after testing. The republication checklist gate passed. The
unchanged legacy release checker still refuses because the baseline lacks
omega_engine_atlas; no standalone release certification is claimed.

The run exercises actual Rust prepare/check and the accounted gateway, not a
browser or HTTP-server smoke test. The external PFP checkout, transitive provider
dependencies, compiler/registry/OS and provider routing remain integration limits.
The retained executables are outside the repository; the portable scoring replay
needs Python with -B and no provider call. This result does not establish general
prompt quality, operator efficacy, learned immunity, quantum purity or real-world
procurement success.
