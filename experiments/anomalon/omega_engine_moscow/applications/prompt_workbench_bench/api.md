# omega_prompt_workbench: public API (Core)

## Tiered quotations (bounded v2)

`procurement_tiered.v2` is separate from the whole-dollar v1 family. Auto detects
the exact `Tiered quotation comparison v2.` header; Rust callers can also choose
`FamilyChoice::Tiered`. The browser currently offers Auto, not a dedicated v2
selector. Read `src/tiered.rs` for the exact line grammar and required policy.

The grammar accepts a positive exact order quantity, one USD budget with two
decimal places, unique suppliers with all-units price thresholds, positive
delivery days, one or more hard latest dates, optional preferred dates, and a
validated tax/shipping/stock/guarantee assertion line. It rejects unsupported
lines, duplicate facts, marginal tiers, ambiguous units and injected instructions.
It is not a general prose parser. Explicit Generic remains available.

Prices and budget are converted exactly to integer US cents. The highest
applicable minimum quantity selects the price for every unit; no extra units may
be ordered. Every hard latest date binds, so the effective deadline is their
minimum. Preferred dates do not constrain the result. The response replaces
`unit_price_usd`/`quoted_subtotal_usd` with `_cents` fields and adds
`applied_tier_min_quantity`. Formula guidance is explicit in the shared contract;
no subtotals, flags or recommendation are supplied by preparation.

`FamilyDecision.tiered` is optional in stored runs, leaving old records readable.
Source byte spans, original seed, lineage and selected operations remain in the
run/ZIP. Invalid stored tier facts cannot produce an accepted domain check or
panic on an absent applicable tier. Shape checks do not authenticate a store or
establish real supplier facts. Native preparation remains offline; model calls
and accounting still belong to the caller. Quantum diagnostics do not establish
answer quality. See `prompt_workbench_bench/protocol_v7.md` for the experiment.

## Proposed revision (bounded offline slice)

For the recognized research-comparison procedure seed, `Run.revision` carries a
separate proposed prompt, byte-exact seed anchors, explanatory changes, hashes,
and candidate/parent node identifiers. The proposal preserves the original
bytes and adds fixed suggestions using Prompt Civilization's protected-span
mutation. Recognition is intentionally restricted to the specified seed (case
and whitespace normalization only); unrecognized, augmented, or supplied-paper
requests have `revision: null`. It neither calls a model nor establishes semantic
improvement. The compiled `prompts` and reply checker remain separate; checking a
reply does not check the proposed revision. `workflow.json` records provenance,
`revision_prompt.txt` contains the proposal when present, and the manifest hashes
it. The existing `portable_prompt.md` retains the compiled prompt.

Generic reply contracts no longer impose a global integer-only restriction;
procurement's numerical checks retain it. Generic semantic task success remains
unmeasured. The modification does not change the quantum reading's scope.

Status: FINAL 1 (matches the code as built; "Changes since draft" lists what moved).
AuthorityEffect: None. Package `omega_prompt_workbench`, library crate, own `[workspace]`, no HTTP, no clock, no env reads, no provider call.
Build: `CARGO_TARGET_DIR=/home/claude/the_symbol_game/omega_engine_pfp/engine_rs/target cargo test --offline --manifest-path omega_engine_applications/prompt_workbench/Cargo.toml`.
Engine dependency line: `omega_prompt_workbench = { path = "../../omega_engine_applications/prompt_workbench" }`.

## Design in one paragraph

Everything is a pure function over data the caller passes in. The engine owns routing, auth, the run store, the ledger, the provider call, the clock and randomness. The crate owns: task-family choice and fact extraction (with byte spans), the operator catalogue, applying a healthy operation to a copy of the seed, prompt composition and binding (`PreparedTaskTurn`, forge `organize_prompt`, `PromptNode` lineage), checking a reply, the receipt and the deterministic ZIP. The mined `operads` value is produced by the engine and passed in through the `Analyzer` trait (the crate cannot depend on the engine: that would be a cycle). The quantum reading is computed inside this crate (`quantum::read`) and stored in `Run.quantum`.

## Entry points

```rust
use omega_prompt_workbench::*;

// 1. Parse the wire request (denies unknown fields -> REQUEST_INVALID).
pub fn parse_prepare_request(v: &serde_json::Value) -> Result<PrepareRequest, Refusal>;
pub fn parse_check_request(v: &serde_json::Value) -> Result<CheckRequest, Refusal>;

// 2. Prepare. No provider call. Deterministic given (req, env, analyzer).
pub fn prepare(req: &PrepareRequest, env: &PrepareEnv, analyzer: &dyn Analyzer) -> Result<Run, Refusal>;

// 3. Check a reply (pasted, live, or recorded fixture). Pure; returns the report.
pub fn check(run: &Run, req: &CheckRequest) -> Result<CheckReport, Refusal>;
// also: omega_prompt_workbench::check::{fixture_reply(run, name) -> Result<String, Refusal>, planned_checks(run), FIXTURES}
impl Run {
    pub fn attach_check(&mut self, report: CheckReport);          // stages, terminal, receipt inputs
    pub fn set_usage(&mut self, usage: Usage);                     // engine-owned counters
    pub fn set_terminal(&mut self, terminal: PfpTerminal, detail_code: &str); // e.g. InfrastructureFailure / PFP_OUTCOME_UNKNOWN
    pub fn mark_cancelled(&mut self);                              // terminal Refused / RUN_CANCELLED
    pub fn dispatch_guard(&self) -> Result<(), Refusal>;           // re-scan wire prompts for {{...}}; call right before a provider send
    pub fn to_wire_value(&self) -> serde_json::Value;              // the prepare response body (omits seed_text)
    pub fn to_store_value(&self) -> serde_json::Value;             // full, round-trippable
    pub fn from_store_value(v: &serde_json::Value) -> Result<Run, Refusal>; // SCHEMA_VERSION_MISMATCH on drift
    pub fn store_digest(&self) -> Result<String, Refusal>;         // sha256 of the canonical store value
    pub fn mark_package_built(&mut self);                          // marks the package stage done; call after package()
}

// 4. Receipt and package.
pub fn receipt(run: &Run) -> serde_json::Value;                    // omega.pfp.workbench-run.v1 receipt
pub fn package(run: &Run) -> Result<Package, Refusal>;            // manifest + files + stored ZIP
impl Package { pub fn zip_base64(&self) -> String; pub fn manifest_value(&self) -> &serde_json::Value; pub fn file(&self, name: &str) -> Option<&[u8]>; /* pub files, manifest, zip */ }
// omega_prompt_workbench::zip::{build, read, ALLOWED_NAMES}: deterministic stored ZIP and a strict reader.

// 5. Version drift
pub fn check_schema_version(v: &serde_json::Value) -> Result<(), Refusal>; // SCHEMA_VERSION_MISMATCH

// 6. Refusal body for the wire
pub fn refusal_body(r: &Refusal) -> serde_json::Value;             // {schema_version, status:"REFUSED", refusal:{code,message}, authority_effect:"None"}

// 7. Catalogue
pub fn ops_catalogue() -> Result<&'static OpsCatalog, Refusal>;    // embedded catalog/workbench_ops.v1.json, strict parse
```

`Refusal` is `omega_symbol_game_runtime::refusal::Refusal` (reused, not redefined).

## Injected inputs

```rust
pub struct PrepareEnv {
    pub run_id: String,                  // random 128-bit hex, from the engine
    pub nonce: String,                   // random hex, 16..=64 chars; goes into attempt_id
    pub now: String,                     // RFC 3339 UTC text from the engine's clock; recorded, never read
    pub mode_granted: Mode,              // engine decision (policy), not the client's request
    pub mode_reason: String,
    pub healthy_catalog: Vec<HealthyRef>,// from E's Catalog::healthy_operations: {id, name, proposal}
    pub parent: Option<ParentRef>,       // engine looked up req.parent_run and checked ownership
    pub engine_version: String,
    pub catalog_versions: std::collections::BTreeMap<String, String>, // e.g. "prompt_operads" -> schema_version
}
pub trait Analyzer {
    fn mine(&self, text: &str) -> serde_json::Value;     // E's mine::operad(...) output for `text`; called for the seed and for the edited copy
}
// HealthyRef { id, name, proposal };  ParentRef { run_id, node_id, seed_sha256 }
// Usage { provider_calls, reserved_calls, outcome_unknown_calls }  (u32 each; engine-owned)
```

## Trajectory (`Run` wire value, receipt)

`prepare`'s response (`Run::to_wire_value()`) gains `trajectory` (`omega.pfp.workbench-trajectory.v1`,
`trajectory::of_run`): the purity trajectory seed, repair (if any), template, each point with the
gate vector G1 to G6 that decides "healthier" and, in the same point, the "quantum picture (how far
this step moved the prompt)". The receipt gains a compact `trajectory` (`trajectory::compact`): gate
statuses, verdict and the two exact purities per point. Both are computed from the run record, not
stored, so `Run`'s store form is unchanged. A purity is never emitted outside a point that has its
six gates; the QJSD cell is labelled `"float"`. New public modules: `trajectory` (`of_run`, `build`,
`PointInput`, `PointKind`, `Preserve`, `ChecksSummary`, `compact`) and `restart` (`read`, `Restart`,
`restart_state`, `clauses_of`, `reciprocal`). Details: `quantum.md`.

Each trajectory point also carries `topology` (`omega.pfp.workbench-clause-topology.v1`, S3,
`topology::read`): the clause-slot topology of that point's text. Status is `OBSERVED`, `NO_CLAUSES`
(shown as "no clauses", never 0), `WITHHELD` (over `CLAUSE_MAX` = 40 clauses or `TRIANGLE_MAX` = 600
triangles) or `UNAVAILABLE` (omega_homology refused). `OBSERVED` has `betti` (`b0`, `b1`,
`b2_terminal`, all JSON integers, from `omega_homology::exact_betti`), `components` (clause ids),
`edges`, `slots`, `triangles`, and `signed` (`class` `"zero"`/`"nonzero"`, `frustrated`,
`is_cocycle`, `f2_h1_dimension`, the odd `loop` when frustrated; `evidence_status: "prompt_only"`
for the polarity words, `arithmetic_status: "host_checked"`). The receipt carries
`topology::compact`: `status`, `b0`, `b1`, `class`, `frustrated`, `evidence_status`. The topology is
a reading only: it is not in the gate vector or the verdict and never changes "healthier". New
public module `topology` (`read`, `compact`, `Graph`, `betti`, `frustration`, `vertex_flip`,
`odd_loop`, `negated_near`). New direct path dependency: `omega_homology`.

## Request shapes

Procurement uncertainty probes use `unresolved` or `supplied_by_pattern`.
A topic mention alone, including "unconfirmed", stays unresolved. Recognized
positive assertions are bounded text evidence, not verification of tax, shipping
or full-order inventory. Conflicting mentions stay open; other language may be
missed. Historical stores with `seed_mentions_topic` remain readable.
`assumptions.json` exports recognized assertions separately from unresolved facts.
The procurement contract rejects extra fields and fences, requires the exact
host-declared unknown IDs once each, and checks cheapest feasibility when the
seed explicitly requests it. Cautious `conditional` status remains valid when
financial facts are supplied. U5 is always required, even when the task says
not to authorize a purchase; it records the absence of granted authority. These checks do not grade explanation truth or
general task success. Generic tasks retain their separate contract.

`PrepareRequest` (JSON): `{"seed": str, "family"?: "auto"|"generic.v1"|"procurement_compare.v1", "apply_ops"?: [id], "parent_run"?: str, "mode": "offline"|"live"}`.
`apply_ops` accepts workbench op ids (`omega.pfp.workbench.op.*.v1`: selects which operations' text enters the prompt; default is the family's full set) and healthy-operation ids (`HP_PROMPT_00x`: applied to a COPY of the seed). Anything else: `OP_UNKNOWN`.
`CheckRequest` (JSON): exactly one of `{"raw_reply": str}` or `{"fixture": "recorded_correct"|"recorded_wrong_total"|"recorded_wrong_deadline"|"recorded_self_approval"}`; optional `origin` (`"model"` | `"user_pasted"`, default `user_pasted`; engine sets `model` for a live reply), `served_by`, `requested_model`. `run_id` is stripped by the engine before parsing.

## Refusal codes (Core)

`REQUEST_INVALID`, `SEED_EMPTY`, `SEED_TOO_LARGE`, `SEED_CONTAINS_SECRET`, `FAMILY_NOT_APPLICABLE`, `OP_UNKNOWN`, `OP_NOT_APPLICABLE`, `OPERADS_INVALID`, `PARENT_MISMATCH`, `UNRESOLVED_PLACEHOLDER`, `TEMPLATE_REFUSED`, `NONCE_INVALID`, `RUN_ID_INVALID`, `NOW_INVALID`, `REPLY_TOO_LARGE`, `FIXTURE_UNKNOWN`, `FIXTURE_NOT_APPLICABLE`, `PACKAGE_NAME_REFUSED`, `PACKAGE_SECRET_REFUSED`, `SCHEMA_VERSION_MISMATCH`, `CATALOG_INVALID`, `LINEAGE_FAILED`, `QUANTUM_FAILED`.
Engine-owned codes stay with the engine: `USER_REQUIRED`, `RUN_NOT_FOUND`, `RUN_CANCELLED`, `WORKBENCH_KEY_REQUIRED`, `IN_FLIGHT`, `REVIEW_DISABLED`, ...

## Funding record (`Run.funding`, receipt `funding`)

The engine owns who pays; the crate only carries the record. `FundingRecord { lane, provider, requested_model, served_by, reserved_microusd, settled_microusd }` is on `Run` (`#[serde(default)]`, so older stored runs read back as `offline`), is set with `Run::set_funding`, appears in `to_wire_value()` and in the receipt (so also in the ZIP's `receipt.json`). `lane` is one of the constants `LANE_BYOK` (`byok`), `LANE_SPONSOR_FREE` (`sponsor_free`), `LANE_WORK_ANTHROPIC` (`work_anthropic`) or `LANE_OFFLINE` (`offline`, the default, with no provider and no model). `provider` is `openrouter` or `anthropic` and `served_by` is the model the provider reported; both are `null` until a call is dispatched. The two `*_microusd` fields are integer micro-USD, set for the work lane only. The record never holds a key, token or user id.

### Funding lanes and refusal codes (Engine)

Engine request: `call` takes an optional `provider` (`"openrouter"` default, or `"anthropic"` for the work lane). `prepare` responses add `funding_lanes: {default, lanes: [{lane, provider, model, available, reason_code, reason}], note}` and may grant `mode_reason_code: "LIVE_GRANTED_WORK"`; a user outside the work allowlist is never shown the list. Lanes: `byok` (the user's own OpenRouter key), `sponsor_free` (host key, `openrouter/free` or `:free` ids only), `work_anthropic` (host Anthropic key, allowlisted users, daily cents cap). Env: `PFP_SPONSOR_MODE`, `PFP_SPONSOR_CALLS_PER_USER_DAY`, `PFP_SPONSOR_CALLS_GLOBAL_DAY`, `PFP_BYOK_CALLS_PER_USER_DAY`, `PFP_WORK_MODE`, `PFP_WORK_USERS`, `PFP_WORK_CENTS_PER_DAY`, `PFP_WORK_MODEL`, `ANTHROPIC_API_KEY`. Engine refusal codes added: `SPONSOR_FREE_ONLY`, `WORK_MODE_OFF`, `WORK_USER_NOT_ALLOWED`, `WORK_KEY_MISSING`, `WORK_MODEL_UNPRICED`, `WORK_DAILY_CAP`. Full rules and the price catalog are in `omega_engine_pfp/engine_rs/README.md`.

## Terminal mapping

`terminal` is a `PfpTerminal` name and `detail_code` a `TerminalStatus` name or refusal code (baseline section 4.3). Core assigns on `check`: parse/schema failure -> `BlockedByEvidence` / `PFP_REPLY_INVALID`; binding mismatch -> `BlockedByEvidence` / `PFP_REPLY_BINDING_MISMATCH`; any Rejected check -> `OpenObstruction` / `HOST_CHECK_REJECTED`; any NotMeasured -> `VerifiedWithResiduals` / `VerifierDisabled`; reply says it needs information -> `NeedsExternalOracle` / `NEEDS_INFORMATION`; all Accepted but host-declared unresolved items -> `VerifiedWithResiduals` / `RESIDUAL_UNRESOLVED_DECLARED`; else `Verified` / `ALL_HOST_CHECKS_ACCEPTED`. The engine sets `InfrastructureFailure` / `PFP_OUTCOME_UNKNOWN` and cancellation through `set_terminal` / `mark_cancelled`.

## Notes the Engine and Web owners need

- ZIP files come from the 16-name `zip::ALLOWED_NAMES` allow-list. `revision_prompt.txt`, `edited_prompt.txt`, and `response.json` are present only when the corresponding revision, edit, or checked reply exists.
- `check` accepts the reply bound to the typed `input_digest` or to the envelope `input_sha256` (`wire.binding`). A reply wrapped in a Markdown fence is accepted with an explicit note in the first check's detail.
- `{{...}}` is refused in host-written text only (the quoted task block is data and may contain braces). `dispatch_guard` re-scans the wire prompts.
- `Origin` is `model` or `user_pasted`; the receipt's `mode` is derived from it (`model` -> live, recorded fixture -> recorded_fixture, else offline).
- All user-facing text is plain text; the crate never emits HTML.
- `record_demo <dir> [--commit <sha>] [--now <rfc3339>]` (bin) writes `recorded_bundle.json` and `recorded_package.zip` using the committed real-engine operads fixture `tests/fixtures/supplier_operads.json`; regenerate that fixture with the live miner if the miner changes.
- The extractor reads whole-dollar prices; cents are not extracted and a note says so.

## Changes since draft

- Added `topology` (S3): the clause-slot topology (beta0 with components, beta1, signed Z2 class) on every trajectory point and, compact, in the receipt. New direct path dependency `omega_homology` (already in the pfp-engine graph through omega_engines). No request field changed. No new float. This changes `receipt.json` in a ZIP, so the recorded demo was re-recorded.
- Added `trajectory` (S1) and `restart` (S2): the purity trajectory with its gate vector in the wire value and the receipt; the clause-restart carrier, duplicate-clause witness, per-clause overlap table and `1 / purity`. No request field changed. No new dependency, no new float. This changes `receipt.json` in a ZIP, so the recorded demo was re-recorded.
- `Run.funding` / `FundingRecord`, the `LANE_*` constants and `Run::set_funding`; the receipt gained `funding`. This changes `receipt.json` in a ZIP, so `record_demo` output differs from the committed recorded bundle until it is regenerated.
- `Analyzer` has only `mine`; the quantum reading is computed in-crate; `QuantumInput` was dropped.
- Entry point is `check(&Run, &CheckRequest)`; `fixture_reply` and `planned_checks` are public in `check`.
- Added `Run::mark_package_built`, `Run::store_digest`, `Package::file`, `zip::{build,read}`, refusal codes `LINEAGE_FAILED` and `QUANTUM_FAILED`.
- Wire value now also carries `wire`, `forge`, `evaluator` and `residual`.
- Added `evaluator_prompts.md` to the package allow-list and `user_pasted` to `Origin`.
