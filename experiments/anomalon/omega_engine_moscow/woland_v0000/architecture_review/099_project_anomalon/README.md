# Project Anomalon — consolidated architecture review

**AuthorityEffect:** None.
**Reviewed:** 2026-11-19.

This directory keeps four specifications of one architecture. The index below is the current reading order. Each source file remains the text of its own claims.

## Reading order

| Order | Path | What it specifies |
| --- | --- | --- |
| 1 | [`self_derivation_sigma_omega.md`](self_derivation_sigma_omega.md) | The typed audit engine. Signature \(\Sigma_\Omega\), packet complex \(C_\Omega^\bullet\), profile perception, and growth only through a typed packet whose authority effect stays `None`. |
| 2 | [`self_maintaining_reasoning_architecture.md`](self_maintaining_reasoning_architecture.md) | How existing engine packages carry the witnessed-difference kernel and pillars P1–P5, and the five relational invariants shared across the CODA estates. |
| 3 | [`000_the_alpha_engine_replayable_harness/`](000_the_alpha_engine_replayable_harness/README.md) | The replayable harness. Proposal, evaluation, and authorization stay separate. Short definition: [`DEFINITION.md`](000_the_alpha_engine_replayable_harness/DEFINITION.md). Specification: [`paper.md`](000_the_alpha_engine_replayable_harness/paper.md). [`OUTLINE.md`](000_the_alpha_engine_replayable_harness/OUTLINE.md) is the earlier skeleton and does not govern where it disagrees with the paper. |
| 4 | [`001_fully_governed_and_auditable_agentic_ai_systems/`](001_fully_governed_and_auditable_agentic_ai_systems/README.md) | The governed swarm. An LLM occupies the proposal hole. A seven-stage perimeter admits, refuses, or stops. Dashboard blindness, compositional assurance, and certificate scope are in the same monograph. |

The Rust harness is [`omega_engine/crates_rs/alpha_engine`](../../../omega_engine/crates_rs/alpha_engine/Cargo.toml). It embeds its own copy of the demonstration receipt at `src/receipts/alpha_engine_receipt.json`. That copy was not part of this deletion.

## Shared architecture

1. **Three acts.** A proposer, including a language model, may suggest. Evaluation prices and quotients. Authorization is a separate license. A high score is not a license.
2. **Replay.** A certified state equals the replay of its finite event history. A refusal carries a type, a scope, a price, and the same replay.
3. **Grades.** A claim leaves only at a declared grade backed by named evidence. Representation evidence does not support a derivation claim.
4. **Local and global.** A locally green observation can hide a global defect when the observer kernel meets the image of the coboundary. Composition of locally valid adapters needs its own witness.
5. **Authority.** `AuthorityEffect` stays `None` unless a human authority rule upgrades it. A receipt records bytes. It does not prove a mathematical payload and it does not authorize a merge.
6. **Pillars.** P1 abstention, P2 measurement provenance, P3 guard transfer, P4 observation budget, P5 claim ledger. The self-maintaining note maps each pillar onto an existing package and a witnessed-difference reference module.
7. **Stopped lines.** No endogenous demand generator, no auto-apply of a unique minimum, no restart from a bare difference, no visit-count heuristic as a cost, no claim that the engine is the engine of reality.

## Removed on 2026-11-19

These paths were packaging. They are not cited as the proof of any surviving claim.

| Removed | Why it left |
| --- | --- |
| `000_the_alpha_engine_replayable_harness/jupyter_notebooks/` | Novice notebooks E0–E8, their plan, and `requirements.txt`. The specification is `paper.md` and `DEFINITION.md`. |
| `000_the_alpha_engine_replayable_harness/images/` | One diagram, `06_three_phases.svg`. The three phases are stated in `DEFINITION.md`. |
| `000_the_alpha_engine_replayable_harness/evidence/` | Committed `alpha_engine_receipt.json`, `reasoning_receipt.json`, `verification.json`, and the 2026-09-10 workflow standing. `verify.py` compares demonstration bytes to the receipt and writes it only on `--regen`. With the file absent, a default run fails closed. |
| `001_fully_governed_and_auditable_agentic_ai_systems/jupyter_notebooks/` | `reviewer_compositional_assurance.ipynb`. Appendix C of the monograph already records reviewer notebooks as non-evidence. |
| `001_fully_governed_and_auditable_agentic_ai_systems/public_export/` | Four PNG figures and the notebook launchers. `code/generate_compositional_assurance_artifacts.py` still draws the figures, and it now requires `--export-dir`. |
| `001_fully_governed_and_auditable_agentic_ai_systems/LICENSE` | One line, `Apache License 2.0 (Code) / CC-BY-4.0 (Text)`. The monograph and the Alpha paper each state CC BY 4.0 on their own title pages. |

## Review findings that this pass did not rewrite

- `paper.md` numbers two different sections 7 and two different sections 8. The reproduction section comes first. The X303 and X310 sections follow and reuse those numbers. The ledger and the 2026-09-23 evidence-status notes govern the later pair.
- `self_derivation_sigma_omega.md` still names encyclopedia entries ENC-1252, ENC-1253, and ENC-1254 that the text itself marks as absent, and it still points at `008_omega_engine_master.md` and `_tables_of_contents.md` as if they sat beside this file.
- `self_maintaining_reasoning_architecture.md` names `omega_engine_applications/wdp_products/` and atlas paths. Those paths are provenance for the molding plan. This review did not re-check that each adapter file is present.
- `001` used to describe Alpha as `../006_the_alpha_engine_replayable_harness`. The code loads `../000_the_alpha_engine_replayable_harness/alpha_engine` by file path. The package README now matches the code.
- GAP-007 `verify.py` no longer requires `LICENSE`, the reviewer notebook, or the four PNGs. Historical change-log sentences that mention those files stay as history.

## Claim boundary

1. **What it supports:** One reading order for the four texts, and a record of the six paths removed on this date.
2. **What it does not support:** A full harness `python verify.py` (tests, mypy, and a receipt match), a Lean build, or a byte match between the Python demonstration and the crate receipt.
3. **Narrowest defensible claim:** On 2026-11-19 the six paths were absent after `git rm`. The harness receipt compare failed closed on the missing file. The Alpha claim ledger resolved 155 evidence names with none unresolved. The governed required-file check passed 63/63.
4. **Next check:** Run the harness unit tests and `python verify.py --no-lake --no-pytest` in the governed package, which also checks source-id coverage, the axiom report, and the scope fences.
