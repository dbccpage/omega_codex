# Symbol Game consolidation programme: record

**AuthorityEffect:** None. **Base:** `origin/main` b84017a30d. **Date:** 2026-12-30.
**Verdict: PASS WITH LIMITATIONS** for the standalone game. The consolidation of the
older implementations is **partial**.

## Phase receipts

### 1. Inventory (PARTIAL)
`code/tools/inventory.py` records every file: 746 here and 15,302 in the five
external trees (`code/audit/`), and 288 Rust files (`code/rust_audit.json`).
Path, hash and category are complete. Meaning was adjudicated for the files marked
with a disposition; 262 Rust files are `UNRESOLVED`, and the external trees were
surveyed by directory and module header, not read line by line.
Pinned references vs main: PFP differs in 16 files, Woland in 2 renames, ANA-003 in none.
Baseline: none of the three deposited crates loads (no workspace version, and
sibling crates absent).

### 2. Contracts and plan (PASS for the decision, PARTIAL for coverage)
- The 181 Python contract modules declared one identical class (all fields
  optional or defaulted, unknown keys allowed), so they admitted the same open set
  and differed only in an embedded copy of the sibling YAML. Verified per file,
  then deleted (`code/contract_migration.json`).
- One twin default mattered: a YAML without `contract_id` got one invented.
  `docs/pcc_obstruction.contract.yaml` is that case; the replacement leaves it absent.
- YAML stays. It holds unique prose and templates whose Rust owners are absent.
- Authority: Rust types. `sg` emits JSON Schema; Pydantic mirrors it and a test
  compares fields, required sets and move variants. Alternatives not chosen:
  hand-kept JSON Schema (a third copy) and PyO3 (build cost; a subprocess is enough).
- Normal forms: none claimed. A rational has one accepted spelling; anything else
  is refused, not rewritten.

Target and order: recover the host, strict JSON and rewriting step into one crate;
API and page over its protocol; delete derived twins; next, port critical peaks and
packets; then retire each legacy crate file by file once nothing is unique to it.
Blocker: the sibling crates (kernel, wdp, operad, prompt_civ, policy and others).

### 3. Implementation (PASS)
Built as described in `code/README.md`.

### 4. Adversarial audit (PASS for Rust, PARTIAL for Python)
Defects found and repaired, each with a regression test:
1. A deserialized problem skipped validation and could panic (legacy).
2. `claimed_defect` was ignored (legacy).
3. Event and state digests concatenated unframed strings (legacy).
4. The host's own preview became unsubmittable when the exact defect exceeded 96
   characters (introduced in this port).
Mutation (`cargo mutants` 27.1.0): 224 mutants, 187 caught, 35 unviable, 1 timeout
(a loop that never ends), 1 missed (the text of a parser type-error message).
Python was not mutation tested. No new repository skill or rule was added; the
regression tests are the captured knowledge.

### 5. Correspondence (PARTIAL)
| Lean file (v4.35.0) | Result | Theorem constants resting on `sorryAx` |
| --- | --- | --- |
| Rewriting | compiles | 0 of 180 |
| SymbolGame | compiles | 0 of 2722 (two depend on `native_decide` axioms) |
| OmegaEngine | compiles | 0 of 2929 |
| Protocol | compiles with `sorry` | 167 |
| Supplement | compiles with `sorry` | 73 |
| DiscreteCochain… | `Graph` namespace compiles; later sections do not | 0 in `Graph` |
| FutureFaithfulness, Replay | not built (need the `Aleph` library) | not run |
| HostFixtures (new) | runs | none (no theorems) |

Counts include generated theorem constants. Claims: `paper_claim_ledger.md`,
`code/correspondence.json`. The paper had no mathematical claims before this pass.
AlephIR was not run, so it contributed nothing.

### 6. Woland plan (PASS)
`../ANA-003-WOLAND/retinue_plan.md`.

## Recovered sources and owners

| Source | Behaviour | Owner now | State |
| --- | --- | --- | --- |
| `symbol_game_runtime/symbol_game_host.rs` | exact defect game with certificates | `code/src/domain` | ported, repaired, tested |
| `…/strict_json.rs` | bounded duplicate-refusing JSON | `code/src/infrastructure` | copied, tested |
| `…/rewriting/reduction.rs` | step and bounded closure | `code/src/domain/rewrite.rs` | copied, tested |
| `…/rewriting/peak.rs` | pinned critical-peak verdicts | Symbol Game | not ported |
| `…/packets.rs` | untrusted candidate vs host record | Symbol Game | pattern only |
| `…/prompt_artifact.rs`, `immune_fence.rs` | prompt compilation, antibody fence | Woland | not ported |
| PFP `domain/bounded_contexts/symbol_game` | stages, modes, eight prompt representations, routing | Symbol Game (representations), Woland (routing) | not ported |
| PFP `infrastructure/yaml` | contracts, gates, wires | unresolved | not ported |
| Woland `domain/packets.py`, `typed_operad.py`, providers | proposals, challenges, model calls | Woland | stays |
| `omega_engine_eis` | antibody and antiskill specs | shared library | stays |
| `omega_engine_pciv` | prompt lineage and verified projections | Omega Engine | stays |
| `omega_engine_operads` | skill catalog, receipts, typed planning | Omega Engine | stays |

Duplicate finding: `symbol_host_runtime` is a renamed fork of
`symbol_game_runtime` (checked line by line for the host file only).

## Gates

| Gate | Status | Evidence |
| --- | --- | --- |
| G1 inventory | PARTIAL | every file listed; most not adjudicated |
| G2 contracts | PARTIAL | engine contracts typed; 227 YAML not unified |
| G3 migration | PASS | 181 deletions, ledger, test |
| G4 Rust | PASS | `cargo build`, `cargo test` |
| G5 Python | PASS | `pytest` |
| G6 API | PASS | e2e scenarios on the real engine |
| G7 UI | PASS | browser test |
| G8 tests | PASS | unit, integration, e2e run |
| G9 adversarial | PARTIAL | Rust mutation only |
| G10 Lean | PARTIAL | table above |
| G11 fidelity | PARTIAL | new claims adjudicated; legacy Lean claims not mapped to the paper |
| G12 correspondence | PARTIAL | fixture-tested, no formal proof |
| G13 knowledge | PARTIAL | regression tests only |
| G14 Woland | PASS | plan |
| G15 repository | see the pull request | |

Operads and a learned antibody are not in the engine. Scenario D shows a rewrite
rule, not an operad; scenario E is one fixed stationary-cut refusal.
