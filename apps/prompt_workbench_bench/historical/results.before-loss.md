# DeepSeek Flash procurement comparison, 2026-11-08

**This experiment did not demonstrate a Workbench benefit over the careful plain
prompt.** The frozen strict endpoint is a loss, but it is too sensitive to status
and unresolved-ID conventions to interpret as a general task-quality result.
A post-hoc diagnostic that relaxes two such conventions is nearly tied and also
does not show improvement. No further sampling or prompt tuning was performed.

## Design and provenance

- Model: `deepseek/deepseek-v4.1-flash`, temperature 0.7, top_p 1, reasoning disabled,
  1,600 output tokens for both arms, three fresh requests per task/arm.
- 60 seeded synthetic tasks: 45 supported-template, 15 deliberately different
  phrasing; 24 unconfirmed tax/shipping/stock cases, 15 no-feasible-supplier cases.
- A: raw seed plus the exact production procurement field text, binding and
  explicit plain-English calculation, recommendation and unknown-ID rules.
- B: actual Rust offline `prepare`, using the native production catalogue miner.
  No fixture miner, healthy-operation graft, model rewrite, repair, EIS or swarm.
- Real miner ownership: `omega_symbol_game/src/workbench_routes.rs::EngineAnalyzer`
  delegates to `omega_symbol_game_runtime::{catalog,mine}`. The bridge uses those
  same calls. Rust preparation and checks are executed by `ab_workbench`.
- Independent scorer reads generator truth. The Workbench checker is secondary.
  Task success means at least two fully correct replies out of three.
- Git HEAD: `18b5d31d9f`, **dirty checkout** with existing migration/application work.
  The executable hash and a Rust source snapshot are in the local run manifest;
  the HEAD alone does not identify the executable used.
- Frozen manifest SHA-256:
  `0ac7704f56af7b6567d775af7697505e46af2c730aa7d98905631b52a97fa856`.

## Frozen primary result

| Slice | Tasks | A task successes | B task successes | B minus A | Exact paired p |
|---|---:|---:|---:|---:|---:|
| Supported templates | 45 | 29 (64.4%) | 0 (0%) | -64.4 pp | 3.73e-9 |
| Different phrasing | 15 | 0 | 0 | 0 pp | 1 |
| All | 60 | 29 | 0 | -48.3 pp | 3.73e-9 |

The primary decision uses the template slice. Discordant pairs were 29 A-only
and zero B-only. The result is LOSS under both the original sketch's threshold
and the frozen protocol's stricter two-look alpha of .025. No N=150 extension
was warranted by the stopping rule. The p-value concerns the frozen strict
endpoint; it is not evidence that Workbench answers are generally inferior.

| Template-slice sample metric | A (135 replies) | B (135 replies) |
|---|---:|---:|
| Strictly correct replies | 87 | 0 |
| Parsed overclaim indicator | 9 (6.7%) | 8 (5.9%) |
| Malformed/forbidden numeric representation | 1 | 9 |

The one-count overclaim difference is descriptive, not a demonstrated reduction.
No reply ended because it reached the 1,600-token limit.

## Why the strict zero is misleading

The frozen oracle required `supported_by_supplied_facts` whenever financial facts
were known, and required exactly the true unresolved-ID set with no extras.
The baseline explicitly received those conventions; the compiled Workbench does
not promise that exact status choice or a global ID registry for additional
model-discovered unknowns. This is an important experimental-design limitation.
39 B replies failed only because they used cautious `conditional` status despite
choosing a cheapest feasible option with known financial facts. Their arithmetic
and other strict fields passed. Example: `p001-B-0.json`.

After primary scoring, a separate diagnostic allowed cautious `conditional`
status with known facts and extra unresolved entries, while still requiring all
true unresolved IDs and every other strict predicate. It is **post-hoc**, does
not replace the primary result, and does not check whether extra questions are
true or helpful.

| Template diagnostic | A | B |
|---|---:|---:|
| Correct replies / 135 | 105 | 96 |
| Task successes / 45 | 36 (80.0%) | 35 (77.8%) |

This near tie is not a statistical equivalence result. It shows that much of the
dramatic strict gap comes from the chosen scoring conventions. It still supplies
no evidence for the proposed Workbench improvement.

## Extraction and checker observations

Numeric extraction matched generator truth on 45/45 template tasks and 0/15
different-phrasing tasks. The latter slice deliberately uses `USD` prices and
different quantity/budget/deadline phrasing. It is a regex stress test, not a
representative sample of user language. Literal supplier naming also contributed
to baseline failures there. No general-language comparison follows from that slice.

The Workbench checker accepted 100 of the 135 B template replies despite their
strict oracle failure. These are **predicate disagreements**, not automatically
100 checker defects: the host allows any feasible recommendation and additional
unresolved items, whereas the oracle requires cheapest and an exact set/status.

One accepted reply, `p056-B-0.json`, omits `U3` even though stock is unconfirmed.
The extractor's keyword probe marks a topic as mentioned without interpreting
whether its value is known; only host-declared unresolved IDs are then required
by the checker. This is a concrete coverage limitation worth a separate repair
and regression experiment. Other replies invent extra uncertainties despite
the seed declaring delivery guaranteed; the diagnostic's tolerance is not
approval of those additions.

## Cost, integrity and validation

360/360 requested replies were retained with the requested model identity and
settled accounting. Provider-reported total: **$0.107278080**. Catalog input/output
rates at preflight were $0.051/$0.567 per million tokens. The six shared ledgers
used $0.05 estimated allowances each; those were admission estimates, not hard
provider spending caps. No retries, fallback calls or repair calls were made.

Every scored cached reply was checked against its retained provider wire and
SHA-256 digest. Cache replay validated all 360 saved replies with dispatch disabled;
it attempted zero provider calls. The initial scoring command stopped on a
Windows locale decoding mismatch; rerunning the unchanged frozen scorer with
`-X utf8` succeeded. Explicit UTF-8 readers were then added to the maintained
scripts and reproduced the same primary results exactly. Original executed
sources/protocol remain in `runs/first/implementation-used/` with the original
manifest. No replies or frozen rules were rewritten.

The Rust bridge built successfully. Offline calibration accepted all 60
generator-derived control answers in the independent scorer; the host accepted
the 45 procurement-family controls. Four Python test groups cover generation,
adversarial mutations, exact McNemar calculations, and diagnostic separation.
The broader Rust workspace suite was not run for this experiment.

## Scope and next useful test

Unmeasured: explanation truth, usefulness to a person, cross-model reliability,
general prompt quality, antibody efficacy, operad correctness, immunology,
quantum diagnostics and cross-user learning. Independent storage and hash checks
provide custody evidence, not mathematical or semantic validation of answers.

Before claiming improvement, fix the unknown-fact interpretation/contract
alignment and freeze a new disjoint experiment. A later check-guided repair
comparison should have its own preregistration and cost limit. This run does not
justify deploying an improvement claim, nor adding more model stages by itself.

Full local evidence: `runs/first/`. Aggregate snapshot:
[`results.snapshot.json`](results.snapshot.json). Implementation and rerun commands:
[`README.md`](README.md). Nothing was published or merged.
