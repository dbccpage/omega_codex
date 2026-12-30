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
A second, adversarial pass treated every claim as wrong and found these, now repaired
with a regression test each:
5. A problem inside the limits took 17 s to open (coprime denominators). Input is now
   bounded in total, moves by common denominator, and sums use one denominator: 0.03 s.
6. A solvable path could not be solved: its answer needed more than the 96 characters
   allowed. Moves now have a limit that an optimal answer always meets.
7. Preview offered proposals that submission refused (bad proposer id or rationale).
8. Proposer ids accepted control and direction-changing characters.
9. A reworded rationale or a dropped refusal left every digest unchanged; the page then
   reported a match. The replay now has a digest of the whole log.
10. The move prompt omitted event ids, so no reader of it could choose a retract.
11. A game that starts at defect zero was SOLVED with no recorded minimum.
12. The API could run a stale release binary in place of a newer debug one.
Mutation (`cargo mutants` 27.1.0, after the repairs): 249 mutants, 210 caught, 35
unviable, 1 timeout (a loop that never ends), 3 missed. Two of the missed ones showed
that no Rust test used fractional weights; one was added and catches both. The third
changes only the text of a parser type-error message.
Python was not mutation tested. No new repository skill or rule was added; the
regression tests are the captured knowledge.

### 5. Correspondence (PARTIAL)
Every Lean file here now builds on Lean v4.35.0.

| Lean file | Result | Theorem constants resting on `sorryAx` |
| --- | --- | --- |
| DiscreteCochain… | compiles; some regressions use `native_decide` | 0 |
| Rewriting | compiles, 33 theorems | 0 |
| SymbolGame | compiles | 0 of 2722 (two depend on `native_decide` axioms) |
| OmegaEngine | compiles | 0 of 2929 |
| FutureFaithfulness, Replay | compile against 8 `fm/lean/Aleph` modules | none in the audited theorems |
| Protocol | compiles with `sorry`, and declares one axiom (`ModeEntered`) | 167 |
| Supplement | compiles with `sorry` | 73 |
| HostFixtures (new) | runs | none (no theorems) |

New proofs: every problem has an optimal section with a certificate
(`Graph.certificate_exists`), the vertex-balance bridge, and a model of the five moves in
which a recorded minimum is always the true one (`Host.run_sound`). No claim in the paper
rests on Protocol or Supplement.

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
| G9 adversarial | PARTIAL | twelve defects repaired; Rust mutation only, Python not mutated |
| G10 Lean | PARTIAL | table above |
| G11 fidelity | PARTIAL | new claims adjudicated; legacy Lean claims not mapped to the paper |
| G12 correspondence | PARTIAL | fixture-tested; the Lean `Host` model is not proved to match the Rust |
| G13 knowledge | PARTIAL | regression tests only |
| G14 Woland | PASS | plan |
| G15 repository | see the pull request | |

Operads and a learned antibody are not in the engine. Scenario D shows a rewrite
rule, not an operad; scenario E is one fixed stationary-cut refusal.
