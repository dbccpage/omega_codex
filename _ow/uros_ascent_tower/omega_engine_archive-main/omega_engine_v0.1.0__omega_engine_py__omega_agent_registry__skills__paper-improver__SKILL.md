---
name: paper-improver
description: "Canonical skill package for paper-improver."
---

**Family:** gtoc-gtla-papers (see [family_registry.md](../_shared/family_registry.md))

## Constraints

## Pipeline position

## Conventions & recurring corrections (autoskill-maintained)

## Procedure (exact order)

## MANDATORY first step — the date

**If no packet exists**, verify the skip was legitimate: a paper carrying load-bearing `[PROVEN]` / `[PROVEN, CONDITIONAL]` claims requires Stage 0. If you find such claims and no packet, **stop and return the paper to `/paper-redteam-dialogue`** rather than editing.
**If `{paper_stem}_update_packet.md` exists, it is the binding patch plan.** Read it first — before the rubric, before the paper. It was produced by `/paper-redteam-dialogue` (Stage 0) over a frozen carrier and gated by the Green referee. Your job in that case is implementation, not editorial judgement.

### Fable campaign overlay

## Update-packet binding (checked BEFORE the rubric)

**Canonical rubric (read it first, do not duplicate it):** [gtoc_gtla_paper_compliance.md](../_shared/gtoc_gtla_paper_compliance.md), especially §5 and Appendices A–C.

## GTOC/GTLA compliance

**Target paper:** the path passed as the skill argument (`$ARGUMENTS`). If none was given, ask for the paper path and stop.

## Protocol metadata

## description: "Stage 1 of the paper-hygiene pipeline — the rigorous-editor 'Improver' pass over a finite-math preprint. Adds/repairs the Part-A rubric (lead sentence, why-care, related-work, worked example, falsifiability, does-not-claim box), claim-types every statement, builds the per-paper Claim Ledger, and appends genuine new proof obligations to the dated global proof ledger. Invoke as /paper-improver PAPER_PATH. Triggers on 'improve paper', 'improver pass', 'paper hygiene rubric', 'claim typing'."

## Mandatory De-Linting & Encoding Cleanliness (`RULE_MARKDOWN_DELINTING_001`)

Every file created or modified during the execution of this skill MUST be de-linted prior to turn completion. Run `/techne-docs-lint-hunter-killer` or `npx markdownlint-cli --fix` to verify **0 linter errors and 0 linter warnings**, and ensure no CP437/Windows-1252 Mojibake character artifacts remain (`RULE_UTF8_MOJIBAKE_CLEANLINESS_001`).
