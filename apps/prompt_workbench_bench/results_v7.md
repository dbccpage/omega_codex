# V7: harder tasks and a formatting ablation

Status: completed. The fresh holdout meets the original bounded win criterion
against the formatting-only control. The requested 60-70% plain baseline was
not achieved; the trial used the separately prespecified exploratory admission.

## Fresh N=60 result

Three samples per task; a task is correct when at least two samples pass the
unchanged independent grader. Pilot responses are excluded.

| Arm | Majority-correct tasks | Correct replies | Malformed JSON | Parsed overclaims | Reported USD |
| --- | ---: | ---: | ---: | ---: | ---: |
| A: plain | 25/60 (41.7%) | 76/180 | 0 | 47 | 0.068124360 |
| B: plain + Workbench format | 30/60 (50.0%) | 89/180 | 0 | 35 | 0.054213024 |
| C: native Workbench preparation | 53/60 (88.3%) | 157/180 | 0 | 9 | 0.054136820 |

Primary C versus B: **+38.3 percentage points**, 23 C-only task successes and
zero B-only, exact two-sided McNemar **p=2.384185791015625e-7**. The >=10-point,
p<.025 and nonhigher parsed-overclaim criteria all pass. C versus A was +46.7
points (28 C-only, zero A-only; p=7.450580596923828e-9). B versus A was +8.3
points, p=.2265625; this does not establish a formatting-only accuracy gain.
All 540 completions ended normally; host and independent scorer agreed on every
reply. No parser repair, decoder enforcement or fallback was used.

This is evidence that the **host preparation package adds value beyond its
formatting guidance on this synthetic family**. B/C system text is identical.
It does not establish intrinsic linguistic prompt quality, general reasoning,
individual operator efficacy, EIS learning or the larger mathematical theory.
The normalizer does real task work: exact cent conversion, applicable-price
selection and hard-deadline intersection. For this closed quotation task, the
host has enough structured information to compute the numeric solution directly;
the study does not show that an LLM is necessary rather than a deterministic
solver. Explanation truth and usefulness are not graded.

Calibration remained imperfect. Its strict sequence failed; a separately frozen
A/B-only rule admitted the closest eligible mix at A 55%, B 50%, before any
N=60 replies. Fresh seed 2026113100 then yielded A 41.7%, below the intended
60-70% target. This prospective relaxation and the weak held-out baseline must
remain visible. No pilot was pooled and no main result triggered an extension.
Main manifest: `50e8a906aa6157ab620f76b75040019e353bee1cb9c785720720419ab14885fb`.
[Main evidence](evidence/v7/holdout-main.results.json),
[admission](evidence/v7/holdout-main.admission.json),
[protocol addendum](protocol_v7_admission.md).

## Matched check-guided retry

All 23 actually rejected C replies, spanning 11 original tasks, received one
additional turn in each control: D generic recheck, E the same candidate and
request plus the native rejected-check report. Same model/decoding. Independent
oracle truth never entered feedback; the host report supplied its own concrete
expected/observed values. This is verification-assisted correction, not evidence
that the model independently discovered the right reasoning.

| Retry | Corrected failed candidates | Extra calls | Extra reported USD |
| --- | ---: | ---: | ---: |
| D: generic recheck | 2/23 | 23 | 0.007008012 |
| E: native check feedback | 23/23 | 23 | 0.007038444 |

On the original 60 tasks, retaining accepted C replies and replacing only its
rejected candidates, C+D has 159/180 correct replies and 53/60 majority-correct
tasks; C+E has 180/180 and 60/60. Each pipeline uses 203 calls across the three
samples per task. These conditional candidate units cluster within original
tasks; they are not 23 independent task trials. The first-attempt result stays
53/60. This is not a universal perfect-answer guarantee or a comparison with a
plain arm given additional calls. Raw first failures remain intact.
Retry manifest: `5485b852cd01c0ee14aeafda095707684cc4b3b30455d4d492284bc27426bff0`.
[Retry evidence](evidence/v7/holdout-retry.results.json),
[pipeline reconstruction](validation/v7/retry-pipelines.json).

## Costs and custody

Main first attempts cost $0.176474204 reported; matched retries $0.014046456.
All this turn's preserved paid calibration, partial successors, main and retry
collections total **1,786 calls, $0.578154540 reported**, ledger **$0.579082**.
Sixty accounting scopes allocated $3.00 in host allowances in total; every
actual action settled, with no unreceipted intent. Primary/mirror audits match.
All reported reasoning-token details were present and zero. Main maximum output
was 1,243 tokens under the equal 3,000-token ceiling; retry maximum was 699.
These are local accounting/provider-usage observations, not an independent
billing audit or provider hard spend cap. No additional paid calls are planned.
[Accounting replay](validation/v7/accounting-replay.json),
[read-only audit CLI](validation/v7/audit_custody.py).

Every complete capsule retains all replies/wires, source/build provenance,
prices, checks, ledger states, frozen implementation and inventories. Both
partial successors and the zero-call preflight are explicitly custody-only ZIPs.
The [capsule index](evidence/v7/capsules.json) lists verified ZIPs and summaries;
all compressed bytes and extracted members are checked before standalone replay.
Expanded copies remain local. V4-v6 are unchanged and replay from their original hashes. See the calibration
history below; none of it is silently replaced by the favorable holdout.

V6 established a bounded formatting improvement over the old Workbench. Its
plain baseline was 57/60, leaving five observed percentage points of headroom;
the original ten-point accuracy endpoint was ceiling-limited in that comparison.
This follow-up preserves the v4, v5 and v6 capsules, reports and protocols.

## Intervention and scoring

The new native `procurement_tiered.v2` family supports exact US cents,
all-units quantity breaks, and the intersection of all hard latest dates.
Preferred dates cannot override hard limits. It preserves the original seed,
source byte spans, selected operations, lineage and export hashes. Its checker
tests selected thresholds, numeric echoes, arithmetic, flags, unknown IDs and
cheapest-feasible recommendations. Other wording, duplicate facts and additional
source instructions refuse. Generic tasks and the original whole-USD family
retain their contracts.

This extends the task contract, not the independent grading rules. The source
bodies of `score.grade` and `score.strict_json` are identical to v6. They already
compare every option field against independently generated, exactly typed truth;
v2 uses `_cents` fields and `applied_tier_min_quantity`. No rounding, coercion,
JSON repair or supplier-label normalization is admitted by the scorer.

The arms are:

| Arm | Input |
| --- | --- |
| A | Raw seed, response fields and shared procurement rules |
| B | Raw seed with the exact Workbench system/format guidance |
| C | Actual native Workbench preparation, with that same system text |
| D, optional | An actual failed C candidate, given a generic extra recheck turn |
| E, optional | That same failed C candidate, given native rejected-check feedback |

B and C have byte-identical system text. C additionally supplies host-selected
price tiers, normalized cents, the effective deadline, unknown IDs and its
selected operation. It does not supply subtotals, flags or recommendations.
C versus B tests this preparation package beyond formatting; it does not isolate
each operation or establish the efficacy of the entire Omega mathematics stack.

All arms request `deepseek/deepseek-v4.1-flash`, temperature .7, top_p 1,
reasoning disabled, and 3,000 output tokens. No provider-enforced schema,
fallback, hidden retry or sample extension is used. The existing gateway caps
remain: 30 calls per $0.05 accounting scope. These bound host admission, not
independently audited provider billing.

## Preserved calibration history

An initial 3,200-token / $0.10-scope preparation was refused before credential
resolution or dispatch. Its zero-call manifest is retained:
`43fd55e1e1fd6e3311e84c913a050256bb87d354692401fb78d0b1c26b426ba5`.
The protocol was corrected to the existing gateway caps before paid collection.

The first paid pilot used larger quantities and ambiguous supplier labels.
It completed all 120 A/B calls: majority-correct A 0/20, B 1/20; neither arm
produced malformed JSON. Many replies shortened `Supplier A00` to `A00` and
were correctly rejected. Arithmetic and constraint errors also occurred. These
results expose a floor and a label confound; they cannot isolate substantive
reasoning difficulty. Its full raw evidence replays from its frozen code.

The automatic next level was stopped at an accounting boundary after 60 of
120 planned calls. Every intent has a settled receipt; mirror states and
receipts match. Its ZIP is custody-only partial evidence, not a completed
task-level trial. No response was repaired or replaced.

| Preserved collection | Calls | Provider-reported USD | Rounded ledger micro-USD |
| --- | ---: | ---: | ---: |
| Label-confounded completed pilot | 120 | 0.038991502 | 39048 |
| Boundary-stopped partial successor | 60 | 0.020463186 | 20503 |
| Total | 180 | 0.059454688 | 59551 |

The completed pilot manifest is
`197775b488022af7830ccd1cb2c7364267c82d8884200b0838e4d9c6c283024f`.
The partial successor manifest is
`225bc7aa4602b52ec987329a387f686b66914f67945fc829306fa4d72aec0aa7`;
its archive SHA-256 is
`65825174b609b270fda8e06cbf04940f8861e70fd43772fe1626a12bd56fc1d1`.

## Corrected diagnostic pilot: signal, with a floor

The separately frozen seed 2026111800 clarified full supplier labels and used
smaller quantities. All 180 calls completed normally; host and independent scorer
agreed on every sample. Majority-correct tasks were A 1/20, B 0/20, C 11/20.
Individual correct replies were A 3/60, B 0/60, C 35/60; malformed replies A 1,
B 0, C 0. Parsed overclaims were A 43, B 43, C 20. C versus B had 11 C-only
and zero B-only task successes (nominal exact p=.0009765625).

This is a diagnostic pilot signal beyond formatting, not the intended N=60 main
result or a general prompt-quality proof. A/B were below the calibration floor,
so the prospective main and retry stages were not dispatched. C still failed
25 of its 60 replies; the checks expose errors rather than certify the prompt.
Provider-reported costs were A $0.022012266, B $0.017658904,
C $0.017721516, total $0.057392686; ledger 57502 micro-USD.
Manifest: `95fc903f04edce09cba0274ffc92d0b18acb0c290fb11b938061c93c32257b9c`.

One concrete failure (`hard-v7-2026111800-000`, sample 0) had a $7,961.58
budget and a $7,962.57 on-time quote. All three arms calculated that quote's
subtotal correctly but marked it within budget and recommended it. This
motivates testing budget margins, not weakening the comparison predicate.

## Margin audit and preserved successor

The 80%-clear-margin pilot (seed 2026112200) completed 180 calls: A 0/20,
B 0/20, C 17/20 majority-correct; individual correct A 2/60, B 2/60, C 51/60.
There were no malformed replies and no host/scorer disagreements. Offline field
audit counted 140 wrong deadline flags in A, 142 in B, zero in C. Budget flags
were wrong 38/39/19 times respectively. No matched known-label row in this audit
had a wrong numeric price, threshold, quantity or subtotal. This localized the
floor to handling competing deadlines rather than multiplication or formatting.
These are row-field diagnostics, not independent model trials.

Reported cost $0.056593090; ledger 56689 micro-USD. Manifest:
`fb14754d143e1e6145a9940bfb0b3db69eb89aae7ff8bbe41f8c54c4d570d697`.
Its successor stopped after 120 of 180 calls, all settled and mirrored, with
reported cost $0.040411284 and ledger 40479 micro-USD. The custody-only partial
archive hash is
`3f16dee8f75a660807ae026039f055d244d7d85c098986293a9c84ad748d644d`.
No partial task majority is included in a complete-cohort result.

## Deadline-mix calibration and prospective main protocol

The stronger shared contract states the already-scored formulas explicitly:
`delivery_days <= min(all hard latest dates)` and
`quoted_subtotal_cents <= budget_cents`. This improves the plain control too;
it does not change the accepted answer predicate. The operator catalog is now
version 3. Malformed stored tier facts fail closed rather than panicking.

Fresh pilot seeds 2026112700, 2026112800 and 2026112900 use, respectively:

| Mix | Quantity range | Three-hard-deadline share |
| --- | --- | ---: |
| 0 | 12-99 | 25% |
| 1 | 60-199 | 40% |
| 2 | 147-487 | 20% |

Other cases have one hard deadline and two competing soft targets. All retain
4-6 suppliers, six all-units price tiers, 80% clear/20% near-cent budget margins,
55% no-feasible cases, 80% tax/shipping unknowns and explicit full labels. Every
pilot has 20 tasks and three samples in A/B/C. C is diagnostic and never selects
difficulty. The first mix with A 60-70% and B <=85% starts a fresh N=60 main
with seed 2026113000. Otherwise the strict sequence ends with no main.

Before any N=60 replies, commit a97819661 separately froze
[protocol_v7_admission.md](protocol_v7_admission.md): if the strict sequence ends
without a main, an exploratory follow-up may choose the closest A to 65% within
50-75%, provided B <=85%, using only A/B and integer tie-breaking. It uses a
separate new seed 2026113100, the unchanged selected mix, and the existing main
allowance. This is a prospective relaxation of pilot admission, not a successful
strict calibration. No pilot response enters the N=60 estimate, and no main
outcome may cause an extension or rewritten success rule.

Completed deadline-mix pilots:

| Mix | Majority A/B/C | Individual correct A/B/C | Malformed A/B/C | Reported USD |
| --- | --- | --- | --- | ---: |
| 0 | 11/20, 10/20, 17/20 | 32/60, 30/60, 49/60 | 0, 0, 1 | 0.058360930 |
| 1 | 8/20, 11/20, 17/20 | 26/60, 30/60, 52/60 | 0, 0, 0 | 0.058219434 |
| 2 | 7/20, 12/20, 15/20 | 23/60, 36/60, 47/60 | 0, 1, 0 | 0.057201768 |

All three completed pilots had zero host/scorer disagreements and only normal
stops. None met the strict admission band, so its original stopping receipt
remains no-main. The prospective addendum selects mix 0 (A 55%, B 50%) by A/B
only and integer distance, with no C-based tie-break. The new holdout uses seed
2026113100 and 60 entirely new tasks; admission.json binds the decision, all
pilot manifest hashes, the original stopping receipt and the frozen rule.

All paid calibration history totals 1,200 calls, reported $0.387633880 and ledger
388272 micro-USD. This includes the two partial successors, with zero unknown
financial outcomes. Those observations are not pooled into the holdout result.

The primary main comparison remains task-level majority correctness, C versus
B, paired exact two-sided McNemar: at least ten percentage points, p<.025 and
nonhigher parsed overclaims for a win. A baseline above 90% is ceiling-limited.
The original non-ceiling loss/inconclusive rules remain. The study is exploratory
after design changes; no cross-run confirmatory claim is made.

Only actual rejected native checks may trigger the optional matched D/E extra
turn, with the same original failed C candidate in both controls. Independent
oracle truth never enters feedback. Retry outcomes and costs remain separate;
failed candidate units cluster within original tasks. No unknown transport
outcome is retried.

Corrected collection allowances are at most $2.40, with $2.00 conservatively
reserved for all prior work, below the authorized $5 session ceiling.

## Validation and limits

The full final native suite passed 146 tests, including malformed-store safety;
the earlier 145-test suite and label-specific checks also passed. The maintained Python
suite, immutable archived suites and five maintained independent/admission/retry cases pass.
All 45 existing Workbench frontend tests pass using the installed dependencies
from the original checkout. V4-v6 replay against their original manifest hashes.
The two distribution tests also pass: eight complete ZIPs replay in isolation,
and both partial archives plus the zero-call archive pass exact custody checks.
The republication gate passes. The unchanged legacy release checker refuses
the baseline's missing `omega_engine_atlas`; no release certification is claimed.

The corrected executable is bound to 5,663 source/build inputs checked unchanged
across compilation, with a clean Rust patch and SHA-256
`659e96a539c23509ccbb380b1f1148b72e726065948fbfce759b9377fd68f316`.
Earlier capsules retain their own different binary/source hashes.
After integrating main, all 146 native tests passed again. The integrated
binary is `d24f6a9f54d284c7d46f7c9789ad53c71ba6ab5eee30f0846ba2c1b3814cb777`
with 5,666 unchanged source/build inputs. All 60 participant prompts and task
bindings are identical to the experimental snapshot; all 586 main/retry check
reports are structurally identical in offline replay. No replacement model calls
were made. [Integration replay](validation/v7/integration-replay.json).

Compiler registry dependencies, the OS and the sibling PFP provider integration
remain external dependencies. Model/provider routing and billing are not
independently attested by these local receipts.

The family is a bounded line grammar, not a general procurement parser. Auto
can detect it; the browser has no dedicated selector or recorded fixture for
it. This round exercises the native bridge and accounted gateway, not a new
browser/HTTP smoke test. Native prepared runs remain offline with zero provider
usage; paid calls are recorded separately by the gateway. The bridge uses the
pasted-reply check path; model identity/cost come from gateway receipts, not that
check-origin label. Multi-user storage, key isolation and arbitrary input
security have not been re-audited here.

Measured properties are strict JSON, exact finite fields/types, arithmetic,
constraint flags, unknown IDs, recommendation rules and reported/accounted costs.
Explanation truth, actual supplier facts, practical usefulness, broad prompt
quality, operator learning and the larger mathematical theory remain unmeasured.
No quantum diagnostic, residual, typed graft or model agreement is used as proof
of quality. Raw evidence hashes establish local byte custody, not provider
authenticity or universal correctness.
