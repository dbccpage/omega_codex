# Two Rules — Expedition I (TR-001–TR-020)

**AuthorityEffect: None.** Live-run data recorded by Nano; expedition views reconstructed offline from the original hash-linked ledger. No repeat model calls were made.

[Open Expedition I](expedition_i/) · [Machine-readable summary](expedition_i/summary.json) · [Plan](plan.md) · [Original ledger](live-ledger.jsonl) · [Original run output](live-run.jsonl) · [Original replay](live-replay.jsonl)

## Run receipt

Source: PR #1970 head `6ec13987ad83bc3501edec13ea1ae499cd75f387` before this evidence-only export.

- Requested model: `deepseek/deepseek-v4.1-flash-1214` through OpenRouter; requested completion cap 393,216 tokens. No application USD caps were configured in the recorded requests.
- 20 dispatches, 20 settlements, 12 parsed proposals, 8 malformed. No additional calls or repairs to historical proposals.
- 19,110 reported prompt tokens, 166,689 reported completion tokens, and **$0.0325416054 known cost across 19 calls**. TR-020 has no recorded cost; the actual total cannot be asserted.
- 9 submitted checks executed; 3 checks refused; 8 not run because the proposal failed parsing. A checked payload does not prove its prose or a universal proposition.
- The entire 40-event hash chain and all 20 historical replay rows reproduced; each settlement matched the original run output. This validates recorded data, not provider attribution independently.
- The adapter retained the requested model, request text, visible reply, aggregate tokens and reported cost; it did **not** retain the provider's original HTTP response, generation ID, served-model identifier, routing provider, finish reason, reasoning-token breakdown, or latency. The per-round `raw.json` is explicitly a recorded event pair, not a recovered raw provider body. Null metadata is unknown.

## Round-by-round findings

Select a response for the original model text. The linked record contains the checker input, scoped outcome and parse diagnostic. Malformed replies remain malformed; their recoverable prose is a proposal, not host-checked evidence.

| Round | Basin | Recorded outcome | Narrow finding or proposed attack |
|---|---|---|---|
| [TR-001](expedition_i/TR-001/response.md) | Symbol Game | [Checked](expedition_i/TR-001/record.json) | Two inputs have equal reports but unequal demand; refinement may both repair and construct. Host checks the collision only. |
| [TR-002](expedition_i/TR-002/response.md) | Antibody | [Malformed](expedition_i/TR-002/record.json) | Distinguish report relabeling from a changed witness; task-preservation proposal. |
| [TR-003](expedition_i/TR-003/response.md) | Operad | [Refused](expedition_i/TR-003/record.json) | Repair versus abandonment; payload references point 2 outside the declared two-point carrier. |
| [TR-004](expedition_i/TR-004/response.md) | Cross-examination (blind) | [Refused](expedition_i/TR-004/record.json) | Absence on observed subset versus absence on full domain; malformed finite structure. |
| [TR-005](expedition_i/TR-005/response.md) | Symbol Game | [Malformed](expedition_i/TR-005/record.json) | Wire protocol must not convert a missing witness into demonstrated absence. |
| [TR-006](expedition_i/TR-006/response.md) | Antibody | [Malformed](expedition_i/TR-006/record.json) | Preserve terms and require fresh evidence against stale receipts. |
| [TR-007](expedition_i/TR-007/response.md) | Operad | [Checked](expedition_i/TR-007/record.json) | First rewrite and composite lose a protected readout; second preserves it. Not a counterexample to composition of two lawful rewrites. |
| [TR-008](expedition_i/TR-008/response.md) | Cross-examination | [Checked](expedition_i/TR-008/record.json) | Two-point example: one observed non-obstruction and an unobserved obstruction. Does not decide how many primitive moves exist. |
| [TR-009](expedition_i/TR-009/response.md) | Symbol Game | [Malformed](expedition_i/TR-009/record.json) | Proposed four-state repair/abandonment collision and unavailable-witness state. |
| [TR-010](expedition_i/TR-010/response.md) | Antibody | [Refused](expedition_i/TR-010/record.json) | Attempted checker coverage attack; invalid finite structure. No false-positive claim established. |
| [TR-011](expedition_i/TR-011/response.md) | Operad | [Checked](expedition_i/TR-011/record.json) | Four-point relation satisfies supplied formulas and falsifies one; broader repair-commutation claim still requires alignment. |
| [TR-012](expedition_i/TR-012/response.md) | Cross-examination | [Malformed](expedition_i/TR-012/record.json) | Observational quotient may forget unavailable versus demonstrated absent. |
| [TR-013](expedition_i/TR-013/response.md) | Symbol Game | [Malformed](expedition_i/TR-013/record.json) | Proposed versioned observer/term distinctions. |
| [TR-014](expedition_i/TR-014/response.md) | Antibody | [Checked](expedition_i/TR-014/record.json) | Empty relations on one point refute the submitted existential implication; does not by itself demonstrate ledger transaction failure. |
| [TR-015](expedition_i/TR-015/response.md) | Operad | [Checked](expedition_i/TR-015/record.json) | The model challenges its earlier line: total fixed-domain tables already decide witness existence. Checker validates a finite example, not universal sufficiency. |
| [TR-016](expedition_i/TR-016/response.md) | Cross-examination (blind) | [Checked](expedition_i/TR-016/record.json) | Three-point incomplete-observation model distinguishes an unobserved obstruction from observed absence. |
| [TR-017](expedition_i/TR-017/response.md) | Symbol Game | [Checked](expedition_i/TR-017/record.json) | Two-point table: report refinement and demand weakening both eliminate a collision; same disappearance does not imply same-task repair. Hold-only formulas checked. |
| [TR-018](expedition_i/TR-018/response.md) | Antibody | [Checked](expedition_i/TR-018/record.json) | Total unchanged table can have empty unavailable status. Hold-only formulas checked; the broader minimality claim remains scoped. |
| [TR-019](expedition_i/TR-019/response.md) | Operad | [Malformed](expedition_i/TR-019/record.json) | Proposed guard for versioned terms in the shared middle. |
| [TR-020](expedition_i/TR-020/response.md) | Cross-examination | [Malformed](expedition_i/TR-020/record.json) | Valid 22-character JSON object `{"type":"json_object"}`, but missing all proposal fields. Final synthesis not obtained. |

## Research review

The most useful outcome is the tension between the initially repeated "third primitive" proposal and TR-015/TR-018's correction. Distinguish:

1. **Object-level actions:** R1 repair / R2 construct.
2. **Guard status:** witnessed obstruction / exhaustive absence / unresolved. A total finite comparison under unchanged terms can decide existence or absence; a partial search need not.
3. **Preservation contract:** a repair must not silently change the carrier, demand, coverage or acceptance terms to make the obstruction disappear.

The recorded checks provide finite illustrations. They do not show that R1/R2 are exhaustive or mutually exclusive, that a decision status is a third object-level rule, or that Aleph/Aperion is proved or refuted. In particular, TR-007's first operation already fails, TR-014's one-point countermodel does not prove transaction unsoundness, and TR-017/018 are hold-only checks.

Rotation of task labels did not prevent repeated versions of the same preservation/absence objection; the late total-versus-partial distinction is worth following, not another repetition of the same walk. The requested final synthesis was not returned.

## Replay without paid calls

From `experiments/sg0`:

    python -m omega_engine_nano.code.cli replay --ledger the_two_rules/live-ledger.jsonl
    python -m omega_engine_nano.code.export_walk the_two_rules/live-ledger.jsonl /tmp/two-rules-expedition-replay

Compare the fresh export's files with `expedition_i/`. The exporter refuses to overwrite an existing directory. It preserves both prompt messages in `prompt.txt`, the exact stored visible text in `response.md`, the recorded event pair in `raw.json`, parser/check state in `record.json`, and available metering in `usage.json`.

## Before another paid campaign

- Retain the complete original provider response and actual metadata before reducing it to a settlement.
- Publish this expedition layout as each round settles; retain the ledger as canonical machine evidence.
- Make the claim-kind field unambiguously a single string (seven replies supplied arrays). Treat old rejected responses as historical, not retrospectively successful.
- Require finite payloads that bind the asserted inference to the checker; keep refusal, a checked false statement, a checked countermodel, and prose distinct.
- Enforce and report an actual spending policy; avoid counting missing cost as zero. No fresh paid campaign is authorized by this report.
