# Operad Walk 2027 — Research Consolidation Report (R06)

**AuthorityEffect:** None (candidate research findings; no automatic promotion into Atlas theorem owners)
**Source Ledger:** [ledger.jsonl](ledger.jsonl) (`sha256: 801525d732dac7d0340a783d4a5b0e38dedada89cc891adae4f672d465b216f9`)
**Model:** `deepseek/deepseek-v4.1-flash-1214` (OpenRouter)
**Calls:** 25 scheduled, 25 settled (`24 answered`, `1 malformed` at `TR-007`)
**Host Checks:** `15 checked`, `6 unverified`, `3 refused` (`TR-001`, `TR-010`, `TR-016`), `1 not_run` (`TR-007`)
**Reported Cost:** `$0.0345581142` (`29,969` prompt tokens, `132,999` completion tokens, `0` missing cost records)
**Corrected Synthesis:** [corrected_synthesis_tr025.md](corrected_synthesis_tr025.md)
**Candidate Antibodies:** [candidate_antibodies.json](candidate_antibodies.json)

> **Scope note:** A host `checked` status means the bounded Python fixture or finite checker returned `checked` on the supplied finite payload (`nano-checker/1.0`). It is **not** a general mathematical proof (`is_general_proof: false`, `promotes_to_theorem: false`).

## 1. Surviving Claims

| ID | Claim | Supporting Rounds | Evidence Scope |
|---|---|---|---|
| OP-R01 | Structural/interface compatibility does not imply semantic or demand-preserving compatibility (`WellTypedGraft !=> DemandPreservingGraft`). | TR-003, TR-005, TR-014, TR-015, TR-023 | Checked finite counterexamples; general theorem open. |
| OP-R02 | `Representable != Observable != Enforced`; field count does not prove schema insufficiency. | TR-011 | Logical/architectural distinction; self-correction inside the walk. |
| OP-R03 | `Witnessed`, `Exhausted` (certified absence), and `Unknown` are three distinct evidence states; `O_{p,d}` empty requires an exhaustion or symbolic certificate, not absence of observation. | TR-006, TR-012, TR-017, TR-018 | Logical distinction; finite decision procedure defined for finite `X`. |
| OP-R04 | The two primitive actions (`RemoveObstruction`, `BuildStructure`) require separate epistemic admission conditions; `Investigate` resolves `Unknown` without proving a third primitive transformation is needed. | TR-004, TR-016, TR-018 | Architectural refinement. |
| OP-R05 | Local resource/budget admissibility does not globalize (`c(f)=6, c(g)=6 <= 10`, `c(g o f)=12 > 10`). | TR-013, TR-020 | Finite counterexample (`(N_0, +, 0, <=)`). |
| OP-R06 | Compatible resource grading + external admission predicate should be tested before introducing enriched/partial operad machinery. | TR-019, TR-020 | Open design candidate. |
| OP-R07 | Declaring an associator operation does not establish coherence without defined semantics, typing, and demand-preserving parenthesization checks. | TR-021, TR-022 | Bounded design constraint. |
| OP-R08 | Sequential narrative synthesis can resurrect superseded claims even when the historical ledger retains the correction (`TR-010 -> TR-012 -> TR-025`). | TR-010, TR-012, TR-025 | Demonstrated failure mode in this run; mitigated by `claims.py`. |
| OP-R09 | Seat names (`Woland`, `Koroviev`, etc.) do not establish resource semantics without explicit resource ports or invariants. | TR-013 | Bounded relabeling countermodel. |
| OP-R10 | A refusal verdict must distinguish its target from a nearby admissible case (discriminating negative/positive controls). | TR-024 | Candidate antibody rule. |

## 2. Finite Counterexamples

- **Middle-port witness erasure (`TR-003`, `TR-005`, `TR-014`, `TR-015`, `TR-023`):** `X = {x, y}` with `p(x) = p(y)` and `d(x) != d(y)` mapped through `x -> m <- y`. Interface-name/readout-string agreement passes while the demand distinction is lost.
- **Name-only Glyph/E3 swap (`TR-002`):** Swapping two amber-labeled nodes passes name-only colour equality while failing demand transport when `d'(x) = d'(y) = 0`.
- **Local budget overspend (`TR-020`):** `c(f) = 6`, `c(g) = 6`, budget `10`. Both pass locally (`6 <= 10`), composite fails (`12 > 10`).
- **Relabeling symmetry (`TR-013`):** Swapping `Woland` and `Koroviev` preserves every readout string and witness status, refuting name-only budget assignment.

## 3. Superseded Claims

| Superseded Round | Claim | Superseded By | Reason |
|---|---|---|---|
| TR-010 | Demonstrated absence requires retaining a witnessed obstruction pair. | TR-012 | Contradictory: when `O_{p,d}` is empty, no witness pair exists. |
| TR-019 | Orthogonal costs/grades necessarily require enriched or partial operads. | Review / OP-R06 | Overstated: test ordinary graded operad + external admission predicate first. |
| TR-025 (final sentence) | Conjunctive requirement of `d(x) != d(y)` for absence/build-structure. | [corrected_synthesis_tr025.md](corrected_synthesis_tr025.md) | Resurrected TR-010 after TR-012 superseded it. |

## 4. Open Mathematical Obligations

1. Formalize semantic/demand-preserving grafting over `X, p, d` in `ANA-005-OPERADS` and Lean 4.
2. Construct a finite 3-operation composable triple and compare both parenthesizations under identical demand `d` and acceptance terms (associativity/coherence experiment).
3. Formalize `Evidence(p, d) = Witness | AbsenceCertificate | Unknown` in CODA / Projection Obstruction.
4. Test whether ordinary `(N_0, +, 0, <=)` grading + external admission suffices for Omega Engine V0 budgets before considering enriched operads.
5. Re-examine `TR-007` (malformed JSON response, host check `not_run`) separately without spending API credits unless a new run is authorized.

## 5. Promotion Ledger (Proposed Only — Not Promoted)

| Proposed ID | Result | Candidate Owner / Cross-Reference | Status |
|---|---|---|---|
| OP-R01 | Structural != semantic grafting | `ANA-005-OPERADS` / PR #2014 | Finite countermodel |
| OP-R02 | Representable != Observable != Enforced | Aleph IR | Retain |
| OP-R03 | Witnessed / Exhausted / Unknown | CODA / Projection Obstruction | Formalize |
| OP-R04 | Epistemic admission for two primitive actions | Omega Engine | Architectural refinement |
| OP-R05 | Local budget != global budget | LGGR / Operads | Finite countermodel |
| OP-R06 | Compatible resource grading | Operads | Investigate |
| OP-R07 | Associator != coherence | Operads | Retain |
| OP-R08 | Synthesis resurrects superseded claims | EIS / Woland (`claims.py`) | Experimental finding |
| OP-R09 | Seat names != resource semantics | `ANA-002-MOSCOW` | Retain |
| OP-R10 | Refusal needs discriminating control | Antibody calculus | Formalize |

## 6. Canonical Evidence vs. Derived Artifacts (R01)

| Path | Classification | Rule |
|---|---|---|
| `ledger.jsonl` | **Canonical evidence** | Append-only hash-linked record; never rewrite. |
| `ledger_expedition/TR-NNN/raw.json`, `prompt.txt`, `response.md` | **Derived from `ledger.jsonl`** | Reproducible offline; preserved here for direct human inspection. |
| `ledger_expedition/TR-NNN/record.json`, `usage.json`, `summary.json` | **Derived from `ledger.jsonl`** | Reproducible offline via `export_walk`. |
| `ledger.jsonl.lock` | **Transient runtime lock** | Never commit; ignored via `.gitignore`. |

### Regeneration Command (Zero API Cost)

```powershell
Set-Location experiments/sg0
py -3.12 -m omega_engine_nano.code.export_walk operad_walk_2027/ledger.jsonl <fresh_output_dir>
```
