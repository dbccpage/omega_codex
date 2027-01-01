# Audit 002 of Anomalon: repairs of the open findings

**AuthorityEffect:** None. **Date:** 2026-12-31. **Verdict:** the bridges, Aleph's default target,
the level notes and one failing test are repaired. Four other items and the open mathematics stay open.
**Follows:** [audit 001](audit_001.md)

Three model subagents (Claude Sonnet 5.6) did the repairs. A separate reviewer (Claude Opus 5.6) then read the new Lean
files, every ledger row, the level notes and the paper against the Lean types. It worked in rounds, each by a fresh
reader. The rounds reported 32, 33, 13, 10, 7, 16 and 24 findings, nearly all of them about sentences, and no false theorem.
One was about a proof: in the games bridge, `rank_eq` used lemmas of the Mathlib file that the bridge is meant to derive from
the core. It is now proved without them. Most of the others left out a condition that the Lean statement has. A closing check of
the last changes, of the rows never changed before and of this page found three more, all on this page. More of this kind
may remain; the ledger now says that the Lean statement decides. The main corrections are listed below. Both are the same family of model, so this is not an independent human review.
No tool here compares an English sentence with a theorem.

## Outcome of each open item

| Item in audit 001 | Now | Evidence |
| --- | --- | --- |
| AUD-026, four pairs matched by reading | Closed for the theorems named in the bridges, with limits below | [ANM-154](../paper_claim_ledger.md#anm-154) to [ANM-157](../paper_claim_ledger.md#anm-157) |
| AUD-031, start word in Aleph | Closed by another route. The original statement stays open | [ANM-158](../paper_claim_ledger.md#anm-158) |
| AUD-030, Aleph's default target | Closed. It builds | `lake build` in `fm/lean`, 145 jobs |
| AUD-023, six fragments | Open. Each file now says at its top that it does not compile and proves nothing | [list](../lean4/README.md#not-built) |
| Level notes, not covered | Audited and corrected | Section below |
| `test_defect_2_sealed_records_immutability` | Passes. The test looked in a folder that no longer holds the rules; three paths changed, no assertion | 42 tests in three files pass |
| `test_cull_candidates.py` | Open. It imports `omega_engine_operating_system`, which is not in the repository | Owner's decision |
| `capability_catalog_compiler --check` | Open. It needs a file from an old commit that a shallow copy does not have. Not tried in a full copy | |
| AUD-012, replayed true positives | Open. Dropping repeats is a design choice for the owner of the gate | |
| AUD-021, two illustrations | Not strengthened. The ledger now names a third, `cm19_4`, and says that `cm19_5` checks only the costs | [ANM-104](../paper_claim_ledger.md#anm-104) |
| Targets 029 to 043, ANM-112, 115, 116, GAP-08 | Not part of this work: new mathematics or outside evidence, not repairs. Target 032 was answered separately by [ANM-129](../paper_claim_ledger.md#anm-129) to [ANM-133](../paper_claim_ledger.md#anm-133), and [PR 1932](https://github.com/dbccpage/omega_codex/pull/1932) records answers to more of them | [prompts](https://github.com/dbccpage/omega_codex/blob/a98186ae39/atlas/000-ANOMALON/docs/campaign_029_043.md) |

## Limits of the bridges

- **What is derived.** Theorems whose names end in `_from_core`. Each bridge ends with checks that they have the types of the
  originals, and says at its top what is not derived. Two of them have no original and so no such check:
  `everyInitialReachesEveryTarget_iff_cuts_from_core` and `exists_hittingOpt_iff_from_core`.
- **Lowest universe.** The core files on gluing, repair and games are stated for types in `Type`. The derived theorems
  hold there. For larger universes the Mathlib files rest on their own proofs.
- **Searches.** The core search and the `Finset` search agree in least cost, or both find nothing, when the core search
  has enough fuel. The chosen sets are not shown to be equal.
- **Games.** A list of outcomes has an order and may repeat. A finite set has neither, so only one of the two round trips
  gives back the same arena.

## Limits of ANM-158

- It is about one fixed rule set and a finite set of marks closed under it, under any numbering of those marks.
- The rules are defined without choice. The finite set of marks and the start state depend on a universal code that
  Mathlib shows to exist, and no program here lists that set.
- The question decided is whether *some* word that allows no further step can be reached.
- The term `Computable startWord` in Aleph is not proved. `startWord` picks a word by choice. The new file replaces it
  by a computed coded word that reaches a final word exactly when the original does.

## What was wrong in the level notes

The ten [notes](../levels) had been marked `production`. They are now `research`. Notes 00 to 07 are `verified`, which here means that
their CODA claims have Lean proofs; 08 and 09 are `source_scoped`, because most of their claims are policy, editorial or open.
Each note says near its top what is proved.

| Note | Was | Now |
| --- | --- | --- |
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

## Errors in the ledger and paper that audit 001 had passed

| Place | Was | Now |
| --- | --- | --- |
| ANM-010 | Joint answers are checked in ANM-106 | In ANM-059 |
| ANM-011 | A target is reachable exactly when a certificate exists | It is *not* reachable exactly when one exists, from a protected start |
| ANM-014 | All states | Protected states |
| ANM-017 | More seeds can remove a protected result | An operation can leave a larger set while it stays inside a smaller one |
| ANM-019 | Every relation contains a largest congruence | Every equivalence relation does |
| ANM-013 | Zero cost breaks minimality | The budgeted graph need not be the smallest; one example |
| ANM-018 | Every old answer is reproduced; an obstruction persists under any lift | From old states with a lifted state over them; when the projection commutes with the maps |
| ANM-028 | A forbidden part makes any whole forbidden | When the forbidden operations form a two-sided ideal, which is assumed |
| ANM-030 | Tests that never err on the same case | That never raise a false alarm on the same case |
| ANM-053 | Directed bounds | Bounds on absolute differences, predicted from consistent values |
| ANM-084 | Count and partial match suffice; no border works for run counts | Kept for the left part only; no border for the greedy count of pairs `00` |
| ANM-087 | Smaller than any partition | Than any partition that respects steps and outputs |
| ANM-117 | A search in every case | When the cases can be listed |
| ANM-123 | The family changes above the margin | Some error above the margin changes it |
| ANM-032 | Any plan of yes/no questions | Plans that ask for one bit at a time |
| ANM-045 | An early stop costs a stated excess | Exceeds the threshold by at most that amount |
| ANM-078 | Breaking an invariant does not reach the target | Need not |
| ANM-125 | Every definition is carried | The definitions the two theorems use |
| ANM-022 | Costs through a boundary need the best plan at each value | At most the sum of the best costs at any value; one example where greed pays double |
| ANM-024 | An invariant of each step holds along every history | When it holds at the start |
| ANM-023 | Growing knowledge becomes complete | A bound on the number of strict gains, when nothing is lost |
| ANM-002, 043 | The least fixed point is reached | From the empty set; as the union of the stages |
| ANM-046 | Any constraint problem | Constraints on pairs over one finite domain |
| ANM-070 | The losing region is the largest obstruction | The safe states outside the winning region are |
| ANM-072, 073 | Finite games; finite states | With natural-number costs; for 073 also deterministic partial steps |
| ANM-082, 083 | Finite nonempty state sets; any number of states | The same, with one next state for each input |
| ANM-102 | The spent budget bounds false acceptances | The starting budget plus what true acceptances earn does |
| ANM-104 | Two illustrations | Three, and one that checks only costs |
| ANM-052 | Pairwise faithful parts | Parts that are each faithful |
| ANM-060 | Greedy removal reaches a minimal subset | A minimal subset exists |
| ANM-091 | The converse fails | It fails when only monotone transformations are considered |
| ANM-012, 068 | Any start; any closed region | A protected start; a closed region that contains it |
| ANM-026 | Infinite rule sets | Finite lists of rules, over any set of statements |
| ANM-036, 108 | A general law from one example | What the example shows |
| ANM-080 | Parity looks random | It is not determined. No probability is proved |
| ANM-093 | Any local answer; on a tree always | Every answer at a scope, when shared variables stay connected; on a tree, every answer at the root |
| ANM-105 | Finitely many members | The minimal members, finitely many |
| ANM-002, 007, 009, 033, 038, 043, 044, 045, 047, 050, 051, 054, 057, 059, 061, 067, 075, 077, 079, 085, 099, 100, 121, 122 | Terms missing, loose or in conflict | Terms stated |
| ANM-030, 052, 054 | "Is" or "still" from one example, or a missing condition | "Can" or "need not", condition stated |
| ANM-034, 043, 067, 073, 077 | One part without a cited theorem | Theorem cited |
| ANM-130, 131, 133 and one sentence in section 7 (from main) | No bound at all; menus "without a repeat"; no choice; state steps not mentioned | There need not be one; different menus; choice for infinite runs; state steps must end |
| ANM-041 | Three parts, evidence for one | Cites the theorems for the first two |
| Paper, sections 1 to 4 | Fewest tags from pairwise conflicts; order matters; a lift "must"; certificates of reachability | Several answers need a hypergraph; no order may work; a lift "can" fail; certificates of failure |
| Paper, sections 6 to 8 | Gluing fails on cycles; two cases; a ban by syntax; no finite set of tests is enough | Consistent answers glue, and cycles can fail; cases; a ban by wording; not while a case the test accepts is untried |
| Paper, v0.2.0 part | Two files said to be in the tree, two line counts; a rank bound on every path; a "zero-axiom" label on two theorems | Marked as recorded at the time; the later theorem without the stream; label removed |
| Audit 001 itself | AUD-013, AUD-017 and two rows under Coherence | Corrected there |

## Seen outside this folder, not changed

- `atlas/ANA-100-CODA/lean4` holds one file, `Coda.lean`, with no build target. Its ledger marks CODA-01 to 04, 07 and 08
  as `PROVED_LOCAL` and CODA-11 as `DECLARED_POLICY`, and links the proofs of all seven to files that are not there. The proofs in this folder cover those seven.
- In the CODA paper, the theorem cited for Policy 8.3 states much less than the sentence. Its ledger and Policy 8.7 disagree on CODA-25.
- Four CODA diagrams disagree with the corrected notes: `coda_03` (over the rationals), `coda_04` (no floating point numbers), `coda_06` (4 local) and
  `coda_07` (parentheses missing in $(L_N + R_N)/2$).
- Aleph has many files outside its default target that do not build, among them `Aleph.Sciences`. The target `AnomalonCosmosStudies`
  points at a folder that does not exist.
- Several files in `docs` (among them the coverage ledger, change register, verification receipts and the campaign prompts) were removed from
  main on 2026-12-31. Links here now point at their last version in Git history.
- [PR 1926](https://github.com/dbccpage/omega_codex/pull/1926) was merged, but a later merge dropped its ledger rows ANM-126 to ANM-128 and an import that
  the core package needs. The import is restored here. [PR 1931](https://github.com/dbccpage/omega_codex/pull/1931) restores the rows.

## Checks

Lean 4.35.0, Mathlib v4.35.0, Linux x86-64.

| Command | Folder | Result |
| --- | --- | --- |
| `lake build` | `atlas/000-ANOMALON/lean4` | exit 0, 63 jobs |
| `lake build` | `atlas/000-ANOMALON/lean4/mathlib` | exit 0, 9089 jobs |
| `lake build` | `fm/lean` | exit 0, 145 jobs |
| `StatementCensus.lean` on the eight new modules | both packages | exit 0, no flags |
| `lean4_anti_pattern_auditor.py --path lean4 --package lean4` | `atlas/000-ANOMALON` | 0 findings. The seven files from main that belong to no build target are listed under "Not built" in the README, which the check accepts |
| `pytest` on `test_concrete_defect_repairs.py`, `test_lean_comment_scanner.py`, `test_lean_statement_shapes.py` | repository root | 42 passed |

The new files use no `sorry`, no `native_decide` and no axiom outside `propext`, `Classical.choice` and `Quot.sound`.

---

## Update 2027-01-01 (audit 003 pass)

This audit's text above is the record of 2026-12-31 and is not rewritten. State at the
[audit 003](audit_003.md) pin (`4c3c7a5193e103c7817c23dcd93c54cb422a3c5f`):

- The Checks table's job counts are those of 2026-12-31. At the audit 003 pin the core package builds
  with exit 0 and the Mathlib package's build at the pin is reported in audit 003; the two files added on 2027-01-01
  (`GreedyAcquisition.lean`, `QuantitativeDuality.lean`) are roots of the Mathlib package from this pass,
  and `InterfaceModes.lean` is a root of the core package, so the seven files "that belong to no build
  target" are now the six fragments; the three scripts belong to no target by design.
- ANM-167 to ANM-173 (`InterfaceModes.lean`) are `LEAN_CORE` in the ledger from this pass: the file was
  compiled standalone (exit 0, standard axioms only) and is now built by `lake build` in `lean4`.
- The level notes discussed below were deleted from main on 2027-01-01 (commit `10299db5b`); the link
  to `../levels` no longer resolves in the tree. The corrections recorded in the table below stand as
  the record of what was wrong in them.
- ANM-191 to ANM-209 (added 2027-01-01, after this audit) are covered by audit 003 and by new records
  in [the claim table](audit_001_correspondence.jsonl).
