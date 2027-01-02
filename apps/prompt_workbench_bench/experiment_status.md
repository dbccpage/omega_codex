Latest status (v6): [matched formatting improvement](results_v6.md), with one residual malformed reply and no established advantage over plain A. V4/v5 remain unchanged.

Current status (2026-11-08): [v4 is complete and preserved](results_v4.md);
[v5 fixes contract fallback but shows no measured accuracy gain](results_v5.md).
The historical v1-v3 loss account below is retained as originally recorded.

# Procurement experiment: fixes ready; evidence recovery required

Update: PRs #1519 and #1520 were merged by the concurrent workflow. The fixes
now live in the canonical Rust owner. A separately labelled v4 recovery run is complete: A 35/45, B 35/45 on the
primary supported slice; A 15/15, B 0/15 on the separate extraction slice. See
[results_v4.md](results_v4.md) and its full new evidence. The
historical evidence loss and interrupted v3 below remain unresolved.

The uncertainty and procurement-contract fixes are ready for code review. The
corrected paid comparison is incomplete. The local benchmark directories,
including the original evidence and fresh receipts, disappeared during v3
collection. These observations were captured in tool output before that loss;
they cannot currently be reverified from retained raw artifacts. No replacement
or regenerated model output is presented as original evidence.

| Run, 45 supported-template tasks | A majority correct | B majority correct | Observed reported cost |
|---|---:|---:|---:|
| v1, original strict endpoint | 29/45 | 0/45 | $0.107278080 |
| v2, fresh tasks and aligned status policy | 0/45 | 36/45 | $0.088086562 |
| v2, post-hoc diagnostic omitting only U5 | 38/45 | 36/45 | No new calls |
| v3, explicit U5 instruction for both arms | Incomplete | Incomplete | Unknown |

The v2 primary `WIN` is confounded. Both arms received the U1–U5 registry,
but the shared rules did not explicitly say to always include U5. B received
that marker in its host-declared list; 126/135 parseable A replies omitted it.
The independent scorer required it. The strict-parser post-hoc diagnostic
removes only U5 from answer and truth, retaining all other predicates. It is
not a preregistered endpoint or a replacement for either primary result.

Before file loss, v2 completed all 360 calls with settled receipts, the requested
DeepSeek Flash identity, and `stop` finish reasons. B matched independent truth
for all 45 extracted fact sets and unknown-ID sets. Its host checker and scorer
agreed on all 135 supported-slice samples. Both arms scored 0/15 on the separate
phrasing slice; B extracted 0/15. This tests a narrow pattern-dependent path,
not general prompt quality, explanation truth, EIS efficacy, antibody learning,
operad correctness or human usefulness.

v3 kept the same scoring predicates and added an explicit shared rule: always
include U5 even for a task saying not to authorize a purchase; infer U1–U4 from
the task when no host list is supplied. It used generator seed 20261110 and
60 new tasks disjoint from the earlier seeds 20261108 and 20261109. The last
saved progress message was 16/360. The next batch could contain up to four
charged calls whose local receipts were lost. Paid work stopped; there are no
automatic retries. The corrected comparison remains unfinished.

The code fixes keep unconfirmed tax, shipping and stock open, scope recognized
assertions to clauses, keep contradictory mentions unresolved, require exact
unknown IDs without duplicates, and enforce cheapest feasibility when explicitly
requested. Procurement rejects extra fields, empty required strings and fences.
Recognized assertions and spans are retained separately in the ZIP assumptions.
Generic prompts retain their separate contract without procurement-specific or
global integer-only instructions. Pattern recognition is not real-world
verification; other wording, per-supplier scope and adversarial language can
still defeat these bounded patterns. Historical stores keep their original
probes; re-prepare a seed to apply the new detector.

Before the directory loss, the isolated base-plus-patch candidate built and
passed 91 Rust tests (51 unit, 4 new uncertainty/export cases, 36 existing
integration cases). Six Python scorer/generator tests passed. Offline calibration
had zero host/scorer disagreements across 513 v2 cases and 501 v3 cases. The
calibrations included correct outputs, missing/invented/duplicate unknown IDs,
wrong arithmetic, binding changes, empty explanations, null feasible choices,
status overclaims and fenced JSON. The raw logs and benchmark implementations
used for those runs are also currently unavailable. The production regression
test sources survived and are included here.

The republication checklist pre-commit gate passed. The separate legacy Git
release checker refused because the base checkout lacks `omega_engine_atlas`;
that checker and its inputs were not changed. No release certification is
claimed. Costs above are provider-reported usage, not an independent billing
audit. Host admission allowances were six $0.05 shards per complete run, not
provider-enforced spend caps. The key stayed in the local environment and is
excluded from this PR.

A draft PR preserves only the scoped code fixes and these explicitly limited
observations. It excludes the shared checkout's staged migration and other WIP.
Do not merge it as a completed experiment. Recover the original directories or
a backup, establish the incomplete calls' outcomes, and pause competing cleanup
before resuming paid collection. No full corrected comparison is available yet.
