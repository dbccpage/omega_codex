# Declared graph diagnosis and permitted repair

AuthorityEffect: None.

`run-graph` is a Woland service entry point for a human-declared rational graph.
It retains the original diagnosis, independently checks every attempted catalog
patch, and selects the least declared edit cost among verified repairs. A repair
does not change the original diagnosis. Nothing here admits a skill, executes an
antibody, extends a carrier, or promotes a claim.

## Reproduce the first slice

Build the native host using an existing Cargo cache (`CARGO_TARGET_DIR`) and the
repository's single-job policy:

```powershell
cargo build --manifest-path omega_engine/crates_rs/Cargo.toml --locked --offline -j 1 -p omega_symbol_game --bin omega_symbol_game
py -3.12 -m omega_engine_woland.entrypoints.cli run-graph --task omega_engine_woland/_fixtures/graph/triangle_repair.json --mode repair --output-dir .artifacts/graph-demo --native-host <absolute-path-to-omega_symbol_game.exe> --fixture
```

The declared edges are AB=1, AC=1, BC=1. AB and BC are protected. The catalog
contains the unchanged state and AC=2; all edit weights are one. Native evidence
gives original Phi1=1, Gamma2=0, and repaired Phi1=0, Gamma2=0 at edit cost 1.
Identity observers cover all three declared edge-residual coordinates.

The command returns the run directory and `receipt_ref`. Keep that reference
outside the bundle and replay it with the same trusted host:

```powershell
py -3.12 -m omega_engine_woland.entrypoints.cli replay-graph --run-dir <returned-run-directory> --receipt-ref <returned-sha256-reference> --native-host <absolute-path-to-omega_symbol_game.exe>
```

Each run has exactly `receipt.json`, `novella.md`, `dda_actions.jsonl`,
`ddc.jsonl`, and `summary.json`, using the existing Woland persistence writer.
Replay checks the receipt digest for each file and the byte identity of the two
tape copies. The summary retains
the exact task, candidates, native requests/outcomes, decode requests/replies,
challenges, source events, and inert learning candidates. The receipt binds all
other files; the ledger is hash-chained. Existing run folders are not overwritten.
The required task and response bytes are retained for replay. Provider secrets
and transport headers are not written by this graph path.

## Declaration and execution contract

[`GraphTaskV1`](../domain/graph_task.py) wraps `HumanProblemCarrier` and constructs
an identity `ProjectionRetraction` for each scalar rational edge. Its JSON format
is illustrated by the fixture. Edge order and source spans follow the existing
carrier contract. Spans use UTF-8 byte offsets. Values and positive edit weights
are canonical rational strings, never floats. The source interpretation is
declared, not inferred or proved faithful to natural language.

The task digest commits to the source text/spans, interpretation, full carrier,
protected edges, complete catalog, weights, observer selections and budget.
Candidate output is exactly a canonical UTF-8 catalog sentence containing
`schema_version`, `task_ref`, and `patch`. Extra fields, duplicate keys, altered
task references, noncanonical bytes, undeclared patches and protected edits are
rejected. A catalog entry cannot override a protected edge. A permission check's
`ACCEPTED` verdict concerns that transformation only; the mathematical result is
separate and requires native certificates.

Default ceilings are 64 catalog entries (including the unchanged graph), 64
attempted candidates, and two total critique rounds. Original diagnosis is
performed first and reused for the unchanged entry; that entry consumes one
search slot. Invalid model proposals also consume an attempted-candidate slot.
Candidate bytes are bounded at 16 KiB, task bytes at 1 MiB; existing carrier,
native request, functional, LGGR and host timeout ceilings remain in force.
Resource refusal is not catalog exhaustion. A catalog with no edit permission
supports diagnosis only. `--mode diagnose` never searches.

Rust evaluates and replays the complete graph request using projection
evaluation/verification, the exact primal-dual Phi1 certificate and closure
Gamma2 check. Rust also computes the exact weighted edit cost. Equal costs are
resolved by canonical candidate digest. `optimality_certified` requires a
verified repair and an independently checked outcome for every declared catalog
entry; its scope is this finite catalog. Verified candidates survive an incomplete
search, with explicit `BUDGET_EXHAUSTED` or `VERIFICATION_INCOMPLETE` status.

For coverage, Rust constructs D=I on the declared edge-residual rational space
and stacks the observers' edge-selection maps Q. No selected edges means the
zero observation map. Native `lggr_soundness` replays rank(QD)=rank(D), retaining
a nonzero blind-spot witness on failure. This is a separate coverage test from
`ZERO_ON_DECLARED_CARRIER`, the existing diagnostic on measured carrier values.
A zero measurement with incomplete coverage remains a locally consistent state
with an explicit blind spot; it is not selected as a verified repair or mined as
a skill.

## Proposals, challenges and learning

With no generation option, native catalog enumeration is deterministic.
`--fixture` explicitly enables offline proposal/critic fixtures; they copy a
catalog proposal and form a counterexample from native evidence. These fixtures
measure integration behavior, not model performance.

Live graph turns are currently refused with `GRAPH_INSTRUCTION_INGRESS_UNBOUND`.
The CLI refuses `--gateway-factory` before importing its module, and the
programmatic builder refuses an injected gateway. A future live path needs an
admitted, task-bound OEWAS plan and OEEIS anti-skill snapshot before provider
construction. The existing adapter remains in the canonical provider adapters
package but does not confer instruction admission.

`DecodeControlReceiptV2` retains request, actual output and language bytes/digests,
the validator and outcome, enforcement provenance and any available tokenizer
profile. Proposal validation checks exact membership in the declared finite UTF-8
language. Critic validation checks bounded, strict JSON with candidate reference,
obligation and rational witness. Rust independently validates actual bytes. A
grammar hash or provider `honored` flag supplies no output certificate. Provider
constraints are recorded as requested; generation enforcement is not attested.
V1 remains historical token/control metadata and is not used to verify graphs.
Both old decode adapters now refuse on verifier exceptions, and default generation
requires an explicitly configured callback or fixture mode.

Critics may challenge consistency or observer coverage on a named candidate.
Rust first replays the original certificate, then checks the submitted dual
feasible obstruction or unsoundness vector through the mathematical owners.
Valid alternative witnesses need not equal the solver's witness. `NONE` records
no challenge; agreement gives no correctness certificate.

The production `GraphIntelligenceReplayAdapter` authenticates exact source-event,
candidate, task and certificate bytes against same-run anchors or an externally
pinned persisted bundle. It reruns permissions, replays the native certificate,
and separately replays the actual D/Q maps for skill harvesting. A positive LGGR
witness is the complete maps plus native replay report; no blind-spot vector is
invented. Persisted custody is rechecked after every native subprocess; redirected
or non-regular controls and unreadable inventories refuse replay.
Native-reproduced critic failures yield antibody review candidates;
structural failures require distinct source events to meet invariant recurrence.
Duplicate events count once. All harvested items remain `CANDIDATE` with
`AuthorityEffect: None`. Admission and guard activation are separate obligations,
including preservation of known valid cases.

Metrics report finite-language proposal validity, checked catalog and verified
repair coverage, checker calls/time (including native process/replay cost), and
candidate-specific native critic localization separately. Fixture provenance is
retained in each turn. These are scoped measurements, not general solver or
model-capability guarantees.

## Method adaptations and limits

The selected design directions come from [Lean Atlas v1](https://arxiv.org/abs/2604.16347v1),
[verified optimization reductions v3](https://arxiv.org/abs/2301.09347v3),
[PICARD](https://arxiv.org/abs/2109.05093), [XGrammar v3](https://arxiv.org/abs/2411.15100v3),
[Grammar-Aligned Decoding v3](https://arxiv.org/abs/2405.21047v3),
[Prover-Verifier Games v2](https://arxiv.org/abs/2407.13692v2),
[FindTheFlaws](https://arxiv.org/abs/2503.22989), [LeanCSP](https://arxiv.org/abs/2607.28459),
and [certified branch-and-bound MaxSAT](https://arxiv.org/abs/2511.10273).
The concrete adaptations are declaration binding, bounded candidate syntax,
counterexample replay and exhaustive finite catalog checking. Their reported
performance and guarantees are not inherited. V1 implements neither unrestricted
natural-language translation nor larger search backends or Lean reformulations.
