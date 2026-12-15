---
name: paper-adversary
description: "Canonical skill package for paper-adversary."
---

**Family:** gtoc-gtla-papers (see [family_registry.md](../_shared/family_registry.md))

## Constraints

## Pipeline position

## Conventions & recurring corrections (autoskill-maintained)

## Verdict (the gate)

## Seven gates (recompute independently; emit findings, do not patch)

## MANDATORY first step — the date

## READ-ONLY (residual C1 fix)

## GTOC/GTLA compliance

## Fable campaign overlay

**Target paper & ledgers:** the path passed as the skill argument (`$ARGUMENTS`). If none was given, ask for the path and stop.

## Protocol metadata

## description: "Stage 2 of the paper-hygiene pipeline — the independent adversarial evaluator that RE-COMPUTES the GTOC/GTLA audit on the frozen carrier + producer diff (READ-ONLY: it emits findings, it does not patch the paper), including a seventh packet-conformance gate auditing the patch against the Stage-0 red-team update packet, then returns ACCEPT or REJECT UNTIL PATCHED. Invoke as /paper-adversary PAPER_PATH. Triggers on 'adversary pass', 'audit paper edits', 'firewall review', 'six gates', 'seven gates', 'packet conformance'."

## Mandatory De-Linting & Encoding Cleanliness (`RULE_MARKDOWN_DELINTING_001`)

Every file created or modified during the execution of this skill MUST be de-linted prior to turn completion. Run `/techne-docs-lint-hunter-killer` or `npx markdownlint-cli --fix` to verify **0 linter errors and 0 linter warnings**, and ensure no CP437/Windows-1252 Mojibake character artifacts remain (`RULE_UTF8_MOJIBAKE_CLEANLINESS_001`).
