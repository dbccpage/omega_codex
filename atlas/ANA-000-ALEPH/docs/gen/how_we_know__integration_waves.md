# Integration waves: moving house one labelled box at a time

> After this page you can say where the project's older work came from, how each batch was brought in, and why a box is opened and checked before anything is shelved.

## The toy

You are moving house. The old house has seven big storerooms (older repositories). Every box gets a label. You open one box, read its packing list, and compare each item with what is already in the new house. Each item then ends up in one of four places: shelved in the new house in your own arrangement, marked "duplicate" (we already have it), kept for reference only, or left in storage with a note saying what is missing. Some boxes turn out to hold things that were mislabelled ("solid gold" that is plated). The checking is the point.

The toy stops matching in one place. In the move, items are carried over. Here nothing is copied: the project's rule is "reconstruct, never copy". Each result is re-stated and re-proved in the new codebase, and the old repository stays read-only.

## Play with it

1. Open `dag/derivations/integration/legacy_2026-11-09/PLAN.md`. Read the opening paragraph: the verdict words (INTEGRATE_LEAN, INTEGRATE_CHECK, INTEGRATE_DOC, DUPLICATE, REFERENCE, SKIP) are the four destinations plus two.
2. Open `WAVE1_REPORT.md`. Each row of its slice table is one box: a module, a node id, a theorem count, a receipt. Its section "Fixes applied during merge" shows boxes were not shelved as they arrived: one node listed 9 of 27 theorems.
3. Open `WAVE4_OWED.md` and read the "Counts" table. This is the storage room with notes.
4. Now try the failing case. In `PLAN.md` find section 4, "Errors, overclaims and false OPEN cells". Pick one entry, for example "DER-70 claims budget conservation", and ask: if I had trusted the label, what would be on my shelf? The label said one thing; the packing list said another.

## What you just noticed

A **wave** is one batch of boxes brought in under one plan and one pull request. A **slice** is one box. A **verdict** is the destination of one claim. An **overclaim** is a label that says more than the contents. An **OWED node** is the note left on a box kept in storage. A **claim registry** is the master list of every item with its verdict.

Each slice was written by one worker and then attacked by a separate reviewer who did not write it. The reports give statuses. **VERIFIED**: the mechanical checks pass, the last review left no open medium or high finding, and every wanted result is carried. **PLAUSIBLE**: the same except that at least one result is carried only in part. **REFUTED**: a statement carried as true was false (Wave 3 report; Wave A report).

## What the project actually establishes

Source repositories. Facts from the Library file `repo_catalog_README_START_HERE.md` (in the project Library, not yet in the repository), pinned to the commits it names.

| Key | What it is | State of integration |
|---|---|---|
| 19L57G1 | "Genesis". Archival copy kept at `atlas/archive/020_finite_obstruction_calculus/030_genesis` (never edited). Pin 217130a | Done: legacy waves 1 to 4 (PRs #25, #31, #37, #38) |
| H3V7N5QF | "Genesis ongoing". Pin e38945d | Done, with 19L57G1 |
| LGGR | `local_green_global_red_lggr`, pin 0b026fa | Partly done: waves A (#35) and B (#36) merged; C and D have no prompt yet |
| PFP | `proposal_fidelity_protocol_pfp`, pin 8050c66; about 2% is mathematics | Same waves as LGGR |
| CW | cognitive warfare, actors, institutions and the limits of superintelligence, pin 15df75f | Same waves as LGGR |
| PFP-Rust | the Rust part of PFP | Reviewed, not integrated |
| TFQM | `theory_of_finite_quantum_mechanics`, `dag/` and `code/` only, pin 127b151 | Reviewed, not integrated *(historical path, retired/not in current tree)* |

Timeline. Dates and PR numbers are from `git log` and the reports; ranges are as each report states them.

| Wave | Date | PR | What it added |
|---|---|---|---|
| Legacy wave 1 (19L57G1, H3V7N5QF) | 2026-11-09 | #25 | 8 Lean modules, DER-87 to DER-94; text corrections (S09); one stdlib check (S10) |
| Legacy wave 2 | 2026-11-10 | #31 | 19 modules, DER-95 to DER-113 (1003 theorems, 264 mutants); two existing modules corrected (S25) |
| Wave A (LGGR, PFP, CW) | 2026-11-10 | #35 | 8 modules, DER-114 to DER-121 (187 theorems, 108 mutants); one Python check; 7 node texts |
| Legacy wave 3 | 2026-11-10 | #37 | 28 modules, DER-122 to DER-149 (1122 theorems, 597 mutants); one Python check. 8 VERIFIED, 20 PLAUSIBLE, 0 REFUTED |
| Wave B (LGGR, PFP, CW) | 2026-11-10 | #36 | 15 modules, DER-150 to DER-164 (415 theorems, 312 mutants); two Python checks; one correction |
| Legacy wave 4 | 2026-11-10 to 11-11 | #38 | Text, ledgers and open items: OWED nodes OWE-18 to OWE-46 (29 nodes); 8 nodes DER-165 to DER-172 for Python checks; no Lean added |
| Waves C and D (LGGR, PFP, CW) | not started | none | Planned in `legacy_2026-11-10/PLAN.md`: C is larger reconstructions, D is ledgers and operational checks. The Library catalog says they have no prompt yet |
| Finite to continuum | 2026-11-11 | #42, reviews #43, #48 | DER-174 to DER-181, OWE-47 to OWE-50; 6 modules (103 theorems), 3 Python checks |
| Computation (Boole to P and NP) | 2026-11-11 | #41, review follow-up #46 | DER-182 to DER-194, OWE-51 to OWE-61, then OWE-62 and OWE-63 from the review; 670 new theorems |
| TFQM and PFP-Rust intake | 2026-11-11 | none | Reviewed, not integrated. A draft plan exists in the Library |

Single slices beside the waves: DER-173 (`RelativePhaseWitness`, PR #40) and DER-195 (`RelativeHolonomyBridge`).

Claim registry (`dag/derivations/integration/legacy_2026-11-09/claim_registry.json`): 40 units, 1455 claims from 19L57G1 and H3V7N5QF, 247 verifier corrections applied.

| Verdict | Claims |
|---|---|
| INTEGRATE_LEAN | 499 |
| REFERENCE | 399 |
| INTEGRATE_DOC | 198 |
| DUPLICATE | 198 |
| INTEGRATE_CHECK | 68 |
| SKIP | 93 |

The file also records 149 countermodels and 71 open obligations. The plan's opening paragraph gives slightly different counts (486, 70, 196, 252, 360, 91). Statuses for all of the above are ARGUED: these are reports, not theorems. What each module proves is PROVED only in its own receipt, under the node it is attached to.

Overclaims the reviews found (why boxes get checked):

- The plan lists 56 entries. On the project side: DER-70 claimed budget conservation, but `AdmissionCount.lean` has no budget identity.
- On the legacy side, "twelfth toNDSt is `s = s`", `p208b`'s H^1 is "9 % 2", and `internal_syntax_logic` claims 330 theorems but has about 75 (PLAN section 4).
- In the TFQM intake review (Library): about 53 "mutation tests" assert `mod is not None or True`, and MUB(6) certificates are literals that together would imply "no fourth MUB in d = 6", which is an open problem.
- During wave A, slice A06 was REFUTED on first review (its sharpness claim was weaker than the legacy one) and fixed. In wave B seven slices were REFUTED in the first round and all were fixed.

What is still in storage:

- Waves C and D, and the 1,152 rating-2 files of TFQM and PFP-Rust, whose draft plan needs the user's approval first (it proposes ids DER-250 to DER-329 and OWE-80 to OWE-109; Library file `integration_tfqm_pfprust_PLAN.md`). NOT YET IN THE REPOSITORY.
- The wave 4 open items: 42 candidates, of which 29 became OWED nodes, 5 were merged, 2 were already settled and 6 were dropped (`WAVE4_OWED.md`).
- One unit, `L57-research-01`, has no map: the mapper failed, so it is not covered (`claim_registry.json`).
- The three-action-principles research package: only slice P1 is implemented (DER-173); everything else is a proposal in the Library (`three_action_principles_README.md`). NOT YET IN THE REPOSITORY.

## What this does not say

- A wave being "merged" means the reviewed statements are in the repository. It does not mean the legacy claims are all true or all carried.
- DUPLICATE does not mean identical. Many duplicate verdicts were downgraded because the project's statement is weaker or sits on a different carrier (PLAN).
- OWED nodes claim no result. They name what would have to be discharged.
- Reviews read statements against docstrings. Wave 4 notes the legacy tree was not rebuilt for its module review.

## Try this next

Pick one row of the wave 3 slice table. Find its module and its DER node in `dag/derivation_dag.json`, and write down: what did the legacy source claim, what does the module state, and what is carried only in part (the report's section 8 lists it)? 

## Words used here

- **wave:** one batch of integration work under one plan and one pull request.
- **slice:** one reviewed piece of a wave, usually one Lean module.
- **verdict:** the destination of one legacy claim, such as DUPLICATE or REFERENCE.
- **pin:** the exact commit of a legacy repository that was read.
- **claim registry:** the master list of claims and their verdicts.
- **OWED node:** a written-down obligation kept for an open item.
- **overclaim:** a label that says more than the content.

## Where this lives

- [Legacy plan, 2026-11-09](../../../../dag/derivations/integration/legacy_2026-11-09/PLAN.md)
- [Wave 1 report](../../../../dag/derivations/integration/legacy_2026-11-09/WAVE1_REPORT.md), [Wave 2](../../../../dag/derivations/integration/legacy_2026-11-09/WAVE2_REPORT.md), [Wave 3](../../../../dag/derivations/integration/legacy_2026-11-09/WAVE3_REPORT.md), [Wave 4](../../../../dag/derivations/integration/legacy_2026-11-09/WAVE4_REPORT.md)
- [Wave 4 open items](../../../../dag/derivations/integration/legacy_2026-11-09/WAVE4_OWED.md)
- [Claim registry](../../../../dag/derivations/integration/legacy_2026-11-09/claim_registry.json)
- [Plan, waves A to D](../../../../dag/derivations/integration/legacy_2026-11-10/PLAN.md), [Wave A report](../../../../dag/derivations/integration/legacy_2026-11-10/WAVEA_REPORT.md), [Wave B report](../../../../dag/derivations/integration/legacy_2026-11-10/WAVEB_REPORT.md)
- [Computation wave report](../../../../dag/derivations/integration/computation_2026-11-11/REPORT.md)
- [Finite to continuum report](../../../../dag/derivations/08_finite_to_continuum/integration_2026-11-11/REPORT.md)
- [Source relevance audit status](../../../../dag/derivations/integration/source_relevance_audit_2026_11_09/REVIEW_STATUS_2026_11_10.md)
- DER-20 migration record (`../../../../dag/derivations/01_pregenesis/der_20_seed_audit/migration.md`, historical path, not in current tree)
- In the project Library, not yet in the repository: `repo_catalog_README_START_HERE.md`, `integration_tfqm_pfprust_PLAN.md`, `TFQM_intake_report.md`, `three_action_principles_README.md`
