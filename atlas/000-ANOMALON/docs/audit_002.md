# Audit 002 of Anomalon: repairs of the open findings

**AuthorityEffect:** None. **Date:** 2026-12-31. **Verdict:** the open findings that were repairs are closed. The open mathematics stays open.
**Follows:** [audit 001](audit_001.md)

Three model subagents (Claude Sonnet 5.6) did the repairs. A separate reviewer (Claude Opus 5.6) then compared the
finished work with the Lean types. Both are the same family of model, so this is not an independent human review.
No tool here compares an English sentence with a theorem.

## Outcome of each open item

| Item in audit 001 | Now | Evidence |
|---|---|---|
| AUD-026, four pairs matched by reading | Closed for the main theorems, with limits below | [ANM-126](../paper_claim_ledger.md#anm-126) to [ANM-129](../paper_claim_ledger.md#anm-129) |
| AUD-031, start word in Aleph | Closed by another route. The original statement stays open | [ANM-130](../paper_claim_ledger.md#anm-130) |
| AUD-030, Aleph's default target | Closed. It builds | `lake build` in `fm/lean`, 145 jobs |
| AUD-023, six fragments | Open. Each file now says at its top that it does not compile and proves nothing | [list](../lean4/README.md#not-built) |
| Level notes, not covered | Audited and corrected | Section below |
| `test_defect_2_sealed_records_immutability` | Passes. The test looked in a folder that no longer holds the rules; three paths changed, no assertion | 42 tests in three files pass |
| `test_cull_candidates.py` | Open. It imports `omega_engine_operating_system`, which is not in the repository | Owner's decision |
| `capability_catalog_compiler --check` | Open. It needs a file from an old commit that a shallow copy does not have. Not tried in a full copy | |
| AUD-012, replayed true positives | Open. Dropping repeats is a design choice for the owner of the gate | |
| AUD-021, two illustrations | Unchanged. They are described as illustrations | |
| Targets 029 to 043, ANM-112, 115, 116, GAP-08 | Open. New mathematics or outside evidence, not repairs | [prompts](prompts/campaign_029_043.md) |

## Limits of the bridges

- **What is derived.** Each bridge ends with checks that the derived theorem has the same type as the original. The
  declarations that are not derived are listed at the top of each file.
- **Lowest universe.** The core files on gluing, repair and games are stated for types in `Type`. The derived theorems
  hold there. For larger universes the Mathlib files rest on their own proofs.
- **Searches.** The core search and the `Finset` search agree in least cost, or both find nothing, when the core search
  has enough fuel. The chosen sets are not shown to be equal.
- **Games.** A list of outcomes has an order and may repeat. A finite set has neither, so only one of the two round trips
  gives back the same arena.

## Limits of ANM-130

- It is about one fixed rule set over a finite alphabet, under any numbering of the alphabet.
- The rule set comes from a universal machine that Mathlib shows to exist. No program here prints its rules.
- The question decided is whether *some* word that allows no further step can be reached.
- The term `Computable startWord` in Aleph is not proved. `startWord` picks a word by choice. The new file replaces it
  by a computed coded word that reaches a final word exactly when the original does.

## What was wrong in the level notes

The ten [notes](../levels) had been marked `production`. They are now `research`. Notes 00 to 07 are `verified`, which here means that
their CODA claims have Lean proofs; 08 and 09 are `source_scoped`, because most of their claims are policy, editorial or open.
Each note says near its top what is proved.

| Note | Was | Now |
|---|---|---|
| 02 | A tie in cost shares the minimum, and this gives "tie-breaking" | Both moves must be on the menu. No rule for ties is given |
| 03 | Rational coefficients | Real coefficients. Rational attainment is not proved |
| 04 | A table of examples without the system it came from | The system is stated and the rows are proved |
| 05 | The retraction law of the tower as established | Recorded in its source as an obligation, not a law |
| 06 | "4 local assignments per edge" | 2 per edge; 4 among the 8 assignments to all three vertices |
| 08 | CODA-24: iterated reasoning steps never leave the evidence set | False without the hypothesis that one step does not leave it. With it, proved by induction |
| 08 | CODA-14, 21, 22, 23, 25 and 26 beside theorems | Declared policy |
| 09 | CODA-13 beside theorems | Editorial. CODA-17 and 18 are open |
| All | Links to Genesis and MSS levels as if they supported the claims | Reading links or analogies, with what the linked page says |
| All | Lean proofs cited in a file that is not in the repository | [LevelClaims.lean](../lean4/LevelClaims.lean) and [LevelClaimsMathlib.lean](../lean4/LevelClaimsMathlib.lean) |

## Seen outside this folder, not changed

- `atlas/ANA-100-CODA/lean4` holds one file, `Coda.lean`, with no build target. Its ledger marks CODA-01 to 04, 07, 08 and 11
  as `PROVED_LOCAL` and links them to files that are not there. The proofs in this folder cover those seven.
- In the CODA paper, the theorem cited for Policy 8.3 states much less than the sentence. Its ledger and Policy 8.7 disagree on CODA-25.
- Three CODA diagrams disagree with the corrected notes: `coda_03` (over the rationals), `coda_04` (no floating point numbers) and `coda_06` (4 local).
- Aleph has many files outside its default target that do not build, among them `Aleph.Sciences` and all of `AnomalonCosmosStudies`.

## Checks

Lean 4.35.0, Mathlib v4.35.0, Linux x86-64.

| Command | Folder | Result |
|---|---|---|
| `lake build` | `atlas/000-ANOMALON/lean4` | exit 0, 61 jobs |
| `lake build` | `atlas/000-ANOMALON/lean4/mathlib` | exit 0, 9089 jobs |
| `lake build` | `fm/lean` | exit 0, 145 jobs |
| `StatementCensus.lean` on the eight new modules | both packages | exit 0, no flags |
| `lean4_anti_pattern_auditor.py --path lean4 --package lean4` | `atlas/000-ANOMALON` | 0 findings |
| `pytest` on `test_concrete_defect_repairs.py`, `test_lean_comment_scanner.py`, `test_lean_statement_shapes.py` | repository root | 42 passed |

The new files use no `sorry`, no `native_decide` and no axiom outside `propext`, `Classical.choice` and `Quot.sound`.
