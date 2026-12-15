---
name: paper-release
description: "Canonical skill package for paper-release."
---

### Mandatory Defect Investigation Logging (`RULE_DEFECT_INVESTIGATION_LOGGING_001`)

**Family:** gtoc-gtla-papers (see [family_registry.md](../_shared/family_registry.md))

## Constraints

**Packet check before pre-flight.** If `{paper_stem}_update_packet.md` exists, confirm `/paper-proof-signoff` recorded its §1 load-bearing corrections as DISCHARGED and that no §2 forbidden claim or §5 nonclaim was weakened in the released text. An undischarged packet at the release boundary is `BLOCKED@release`, not a pre-flight warning (compliance §5).

## Pipeline position

## Conventions & recurring corrections (autoskill-maintained)

## Output

### Coupling & Firewall

### Red Flags (BLOCK pre-flight)

### Mandatory Cross-Checks

## QM Campaign Overclaim Audit

## Strict checklist (report and route violations; do not pass until all met)

## MANDATORY first step — the date

## GTOC/GTLA compliance

## Fable campaign overlay

**Preconditions:** stages 2 (`/paper-adversary` = ACCEPT) and 3 (`/paper-proof-signoff` = APPROVED) passed. If invoked standalone without evidence of those, warn and ask to confirm before proceeding.
**Target paper:** the path passed as the skill argument (`$ARGUMENTS`). If none was given, ask for the path and stop.

## Protocol metadata

## description: "Stage 4 of the paper-hygiene pipeline — release PRE-FLIGHT ONLY. Scrubs leftover tags, checks citations/vocabulary/formatting, cross-checks the paper's theorems against the encyclopedia, and emits the Zenodo metadata block + RELEASE PRE-FLIGHT: PASSED. Building .tex/.pdf and zipping archives is NOT in this stage — it moved to the separate /paper-build skill (operator ruling 2026-06-11), author-invoked per-paper. Invoke as /paper-release PAPER_PATH. Triggers on 'release paper', 'zenodo', 'release candidate', 'pre-flight'."

## Mandatory De-Linting & Encoding Cleanliness (`RULE_MARKDOWN_DELINTING_001`)

Every file created or modified during the execution of this skill MUST be de-linted prior to turn completion. Run `/techne-docs-lint-hunter-killer` or `npx markdownlint-cli --fix` to verify **0 linter errors and 0 linter warnings**, and ensure no CP437/Windows-1252 Mojibake character artifacts remain (`RULE_UTF8_MOJIBAKE_CLEANLINESS_001`).
