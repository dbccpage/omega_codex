# Fresh v4 comparison: no fully-correct advantage

The Workbench did not beat the plain prompt on the frozen primary endpoint.
Both arms were majority-correct on 35/45 supported-template tasks (77.8%). The
paired difference is 0 percentage points, with five A-only and five B-only
successes and exact two-sided McNemar p=1.0. The predeclared rule labels this
LOSS because the improvement is under five points. Collection stopped at 60
new tasks; no extension, repair, model switch or automatic retry was used.

| Slice, majority of three samples | A: plain prompt | B: Workbench |
|---|---:|---:|
| Supported templates, primary | 35/45 | 35/45 |
| Other phrasing, separate coverage test | 15/15 | 0/15 |
| All tasks, secondary pooled result | 50/60 | 35/60 |

B's other-phrasing score is forced to fail by the frozen extraction policy:
its dollar-sign patterns did not read USD/lead-time wording, so it routed those
15 tasks through the generic family. That changes the response contract and
withholds the procurement checks. This is a pipeline coverage failure, not an
independent semantic grade of those generic answers. The plain model handled
that wording under the supplied procurement schema. The pooled -25-point gap
is secondary and must retain this qualification.

On supported templates, A had 100/135 fully correct samples and B 97/135. Parsed
overclaim indicators were A 18/135 and B 17/135; they are parser-dependent flags,
not evidence that B is semantically safer. Strict parser failures were A 1/135
and B 12/135. A had one duplicate-key failure; B had eleven JSON syntax failures
and one duplicate key. No reply was fenced and all 360 finish reasons were stop.
The failures therefore do not establish output-token truncation. These failure
categories are post-hoc descriptions; primary predicates and grades are unchanged.

The detector extracted all 45 supported fact sets and exact unknown-ID sets.
The host checker agreed with the independent scorer on all 135 supported B
samples. The offline calibration passed 507 correct/mutated answer cases with
zero disagreements, including U5 omission, duplicates, invented unknowns,
binding changes, wrong arithmetic, status overclaim and fenced JSON. Seven
Python custody/scorer tests and 91 scoped Workbench Rust tests passed. CI first
found a standalone-module import setup error; a pytest entry-point bootstrap
fixed it without changing the frozen code. The CI importlib recipe passes all
14 cases (the same seven in maintained and archived copies) in an isolated copy;
the untouched evidence then replays successfully. This
supports bounded contract alignment, not broader task or explanation quality.

Every call settled with the requested deepseek/deepseek-v4.1-flash identity.
Provider-reported cost was $0.089218394. Per-call rounded ledger charges total
89,408 micro-USD ($0.089408), within the six $0.05 host allowances. Both complete
ledger copies agree, and all 360 reply and wire pairs match byte-for-byte.
Reasoning was requested off; provider usage metadata nevertheless reports one
reasoning token in total, whose meaning was not independently verified. Cost
and token metadata are provider reports, not an independent billing audit or
a provider-enforced hard spend cap. Charges for the deleted interrupted v3
remain unknown; none of those actions were retried.

The [protocol](protocol.md), inputs and source were frozen in pushed checkpoint
[a29a7f676ea7](https://github.com/dbccpage/anomalon/commit/a29a7f676ea7d943760df11ca2c858a669bc83f6)
before paid dispatch. Manifest SHA-256:
`50c41af2ff4dc4e751903cdae81308195c899c81439918bfef17a2fb6fcee5f5`.
The measured source is main at 5e1a29e90c73f314374f527d127ef41069648af9,
which includes the migrated Rust owner. Build inputs were checked unchanged
before/after compilation and again during preparation. External compiler,
registry, OS and provider behavior remain integration limitations.

[evidence/v4](evidence/v4) retains the frozen implementation, tasks, prompts,
serialized source bytes, all 360 replies and provider wires, price snapshots,
independent score rows/results, ledger-state exports and a byte inventory.
[The integrity receipt](validation/v4-integrity.json) records a complete offline
replay of request/reply/wire hashes, model identity, score and rounded accounting.
Verification rejects altered inventories, nonregular controls and same-byte
NTFS junction substitutions. These checks do not authenticate a provider's
signature or rule out every filesystem race. The exact executable and two live
artifact copies remain outside the checkout; no key, binary or build cache is
committed. Portable replay needs Python 3.12+ with `-B` and no model/provider call; this
prevents Python from adding bytecode files inside the immutable capsule.

Historical v1/v2 source versions and aggregate tool outputs are retained under
[historical](historical). The deletion commands were independently found in the
migration transcripts. Original raw replies, wires and accounting databases
remain unrecovered; reconstructed source or new v4 replies are never substituted
for them. The original v2 apparent win remains confounded by the missing explicit
baseline U5 instruction. Both v4 arms explicitly receive that requirement.

This is an exploratory follow-up after design changes, not a familywise-controlled
confirmation across all runs. It measures one synthetic task family and one model.
Explanation truth, real procurement outcomes, human usefulness, EIS learning,
antibody efficacy and general operad correctness remain unmeasured. Neither
quantum purity, residual scores, typed grafts nor model agreement proves quality.
A future product change should preserve the user's task contract when extraction
abstains; this run does not implement or evaluate that follow-up.
