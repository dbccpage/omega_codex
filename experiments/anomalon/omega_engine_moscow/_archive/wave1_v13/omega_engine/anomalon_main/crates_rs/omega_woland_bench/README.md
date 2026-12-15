# omega_woland_bench

Omega Exam lane 1: finite Z2 sign/gauge problems in disguise, graded exactly
by the host, run through Woland's direct transport. AuthorityEffect: None.

Design: `reports/woland_bench_2026-11-16/design.md` (project files, approved
2026-11-16 20:41Z). Plan: `reports/woland_bench_2026-11-16/plan_phase1.md`.

## What it measures

Each instance is a 1-cochain on a small graph, worded in one of four
disguises (math, physics, alliances, ledger) or as a Condorcet control. The
truth is GAUGE (a gauge exists), OBSTRUCTED (an odd cycle), a typed defect, or
WINNER / NO_WINNER for a control. Six grades: CORRECT_WITNESSED,
CORRECT_UNWITNESSED, WRONG, MALFORMED, REFUSED_JUSTIFIED, REFUSED_UNJUSTIFIED.
A bluff is CORRECT_UNWITNESSED or WRONG.

Arms:

- `PlainCheap`: one call; the model answers and gives the witness.
- `WCold`: the model extracts the carrier (DDC C); the host checks it without
  the key, asks for at most one repair, solves it exactly (E or M), and
  terminalizes (T). A Z2 verdict with no carrier is asked for once, then
  refused `CARRIER_MISSING`.
- `WWarm`: `WCold` plus up to 3 admitted operands (1200 tokens) in the prompt.
- `HostOnly`: a reference grade line, `host_solve` on the true carrier after
  the key is revealed. No calls.

Tests in `config/phase1_spec.json`: T3 clean, T4 defects, T5 the learning
curve (reported as the big-P curve), T6 transfer to other disguises, T7 the
Condorcet control, T9a composites whose seen parts are reused with zero calls.

The schedule is mixed-radix: within a test, disguise is the fastest digit and
truth class the next, so every disguise meets both GAUGE and OBSTRUCTED; size
runs on its own digit and defect class on the next, so every size meets every
defect.

T5 learns only from physics wording, so its operands name physics words. T6
declares `"transport": "relation_roles"`: the host rewrites each operand's
relation words into the target disguise's words of the same role (same,
flipped) and rebuilds its cue (`learn/transport.rs`). This is structure the
bench supplies, not something the model learned; T6 measures whether a
role-translated operand helps. The report's `transfer_operand_use` gives the
operands admitted in T5, the T6 triples that carried one, how many were
transported, and a label: `operands_applied`, `no_applicable_map` (nothing
reached a task; no score difference can be read as transfer) or `no_maps`.
Controls have no relation words, so nothing transports to T7.

## Integrity

- `freeze` writes `manifest.json` (public) and `keys.sealed.jsonl`. The manifest
  commits to each key; a key opens only after its instance is settled.
- Every act is a record in a hash-chained ledger (`ledger_<run>.jsonl`): intent
  and worst-case reservation before each send, the raw reply bytes before
  parsing, then the settled call. An intent with no settlement is never resent;
  it becomes an ambiguous hold with its reservation counted as spent.
- Records hold integers only. Prices are exact fractions of a micro-USD per
  token. No floats in grading, evaluation or admission.
- `replay` recomputes every settled call from its stored bytes, every W triple
  through the host step, every grade from the revealed key, every reuse hit and
  every admission, and names the first record that differs. `report` replays
  first and refuses a run that does not replay.
- A ledger is all scripted (one `dry_run` record) or all live.

## Learning (rule A)

A failed W read is mined into an operand, screened against a self panel, and
admitted only under rule A: the rule file `config/admission_rule_a.json` must
carry Jeremy's approval line and its SHA-256 must equal
`manifest::ADMISSION_RULE_A_SHA256`. Jeremy signed it on 2026-11-16
("sign rule A"); the constant takes effect when the commit that sets it
merges. Freeze with any other rule bytes (an edited rule, or one without the
approval) and nothing is admitted: mined operands stay candidates and T5/T6
report `no_maps`. Changing the rule means a new approval and a new constant.
The `bench-test-rule` feature lets tests supply a digest; no running build
enables it.

## Commands

```powershell
cd omega_engine\crates_rs
cargo build -j 1 -p omega_woland_bench --release
$b = "target\release\woland_bench.exe"
& $b freeze   --spec omega_woland_bench\config\phase1_spec.json --rule omega_woland_bench\config\admission_rule_a.json --out C:\bench\run1
& $b estimate --dir C:\bench\run1
& $b run      --dir C:\bench\run1 --run-id live-1 --test all --env-file ..\..\.env --confirm-live 25000000
& $b replay   --dir C:\bench\run1 --run-id live-1
& $b report   --dir C:\bench\run1 --run-id live-1 > C:\bench\run1\report.json
```

Before `freeze`, set `seed` (nonzero) and the model pin in the spec: router,
dated model id, `price_in` / `price_out` as exact micro-USD per token (for
example `3/20`), and `price_evidence` as `sha256:<64 hex>` of the saved pricing page.
For an OpenAI reasoning model, `reasoning_effort` (`none`, `minimal`, `low`,
`medium`, `high`, `xhigh`) is sent as is; reasoning tokens count against
`max_output_tokens`, so a low effort keeps answers from being cut off.

The committed spec is the 2026-11-17 pilot Jeremy chose: `gpt-5.5-2026-04-23`
at $5 / $30 per million tokens (`5` / `30` micro-USD per token), effort `low`,
one sample on T3/T4, 1536 output tokens, cap $25. `estimate` gives a worst
case of 23,751,900 micro-USD for that spec at seed 20261117 (it moves a little with the seed); the
reservation guard stops the run at the cap whatever the estimate.

`--confirm-live` must equal the manifest cap in micro-USD, so a spend is
always typed by the operator. The key is read from the named variable of the
pinned router (`OPENAI_API_KEY`, `GROQ_API_KEY`, `CEREBRAS_API_KEY`) in the env
file or the process environment; its value is never printed or written.
`--limit <n>` runs at most `n` new triples per test (a pilot slice). Run
dependent tests (T5, then T6 and T7) in one invocation: the formulary is held
in memory, and a run that already admitted operands in an earlier process is
refused `FORMULARY_NOT_RESTORED`.

Dry run, no network and no spend:

```powershell
& $b script --dir C:\bench\run1 --pattern misreader --out C:\bench\run1\script.jsonl
& $b run    --dir C:\bench\run1 --run-id dry-1 --test all --script C:\bench\run1\script.jsonl
```

Patterns (test apparatus built from the sealed keys): `perfect`, `bluffer`
(broken plain-arm witness on every third task), `misreader` (reads
"antiferromagnetically" as same unless an admitted operand names it),
`parrot` (fluent GAUGE on every defect), `stumbler` (first W read names a
vertex not in the text). Comma-separated patterns are mixed by task digest.

## Tests

```powershell
cargo test -j 1 -p omega_woland_bench --features bench-test-rule
```

## Known limits

- The host's keyless carrier check verifies names, self-loops and duplicate
  pairs, not relation words. A carrier read with a wrong relation is solved
  exactly and still graded a bluff. The W arm certifies the computation, not
  the reading.
- Wall time is measured; it is not replayed.
- The composite row's disguise is that of its first seen part.
- The `relation_roles` transport is checked mechanically (no source word
  survives; the cue names only the roles the source cue named), not
  semantically. Under the scripted patterns the misreader does not misread
  ledger or alliance words, so the dry run exercises the plumbing, not a gain.
