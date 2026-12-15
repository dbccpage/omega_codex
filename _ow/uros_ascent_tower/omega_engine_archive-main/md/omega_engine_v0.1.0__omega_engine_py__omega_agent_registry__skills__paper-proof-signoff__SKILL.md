---
name: paper-proof-signoff
description: "Canonical skill package for paper-proof-signoff."
---

### Mandatory Defect Investigation Logging (`RULE_DEFECT_INVESTIGATION_LOGGING_001`)

**Family:** gtoc-gtla-papers (see [family_registry.md](../_shared/family_registry.md))

## Constraints

## Pipeline position

## Conventions & recurring corrections (autoskill-maintained)

## Procedure

## MANDATORY first step — the date

## GTOC/GTLA compliance

## Fable campaign overlay

**References:** the shared [gtoc_gtla_paper_compliance.md](../_shared/gtoc_gtla_paper_compliance.md), especially §5 and Appendices A–C, and the paper's claim ledger companion **`{paper_stem}_claim_ledger.md`** (compliance §5c; accept legacy names only until migrated).
**Target paper:** the path passed as the skill argument (`$ARGUMENTS`). If none was given, ask for the path and stop.

## Protocol metadata

## description: "Stage 3 of the paper-hygiene pipeline — the proof & LEAN4 sign-off gate. Reviews every proof in the paper, proposes LEAN4 targets to the global proof ledger, reads and audits existing .lean files (sorry-free, axiom audit, premise inhabitation/vacuity check, rfl triviality detection), runs lake build when a Lean project is present, verifies every load-bearing theorem/lemma/proof is secured and accurate in the encyclopedia (entries + per-paper ledger view, consistent across paper/ledger/encyclopedia), and emits PROOF SIGN-OFF: APPROVED or BLOCKED before release. Invoke as /paper-proof-signoff PAPER_PATH. Triggers on 'proof signoff', 'review proofs', 'lean review', 'check the proofs', 'lake build'."

## Mandatory De-Linting & Encoding Cleanliness (`RULE_MARKDOWN_DELINTING_001`)

Every file created or modified during the execution of this skill MUST be de-linted prior to turn completion. Run `/techne-docs-lint-hunter-killer` or `npx markdownlint-cli --fix` to verify **0 linter errors and 0 linter warnings**, and ensure no CP437/Windows-1252 Mojibake character artifacts remain (`RULE_UTF8_MOJIBAKE_CLEANLINESS_001`).
