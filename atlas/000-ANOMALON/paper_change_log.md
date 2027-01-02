# Anomalon change log

**AuthorityEffect:** None.

## 1.20 (2027-01-01)

**ANM-209 promoted.** The proof of `KUnitNatPacking_isPacking` in
[QuantitativeDuality.lean](lean4/QuantitativeDuality.lean) was completed by PR #1994 (merged
2027-01-01): the placeholder tactic and `sorry` in its second component are replaced by a proof by
cases on the six rules of the triangle system, collapsing each per-rule sum to the unique supporting
set. The completed proof block was verified in a standalone harness (Lean 4.35.0, Mathlib v4.35.0
oleans from cache, exit 0, no sorry warnings; `#print axioms` [propext, choice, Quot.sound], no
`sorryAx`), and the merged file's text scan finds no `sorry`, `admit` or placeholder tactic.
ANM-209 therefore moves from `DRAFT` to `LEAN_SOURCE` (counts: `DRAFT` 4 to 3, `LEAN_SOURCE` 18 to
19), the ‡ marker is removed, and the stale "not proved / open" wording is corrected in the paper
(header, section 3, and "What is checked"), in ANM-203 and ANM-208, and in this ledger's header and
section S notes. It is not `LEAN_MATHLIB`: a completed whole-file `lake build` of the Mathlib
package has still not been seen by any pass (audit 003's build stopped at 9,056 of 9,101 jobs with
the two new files among those not recompiled), and that build remains owed. No declaration in the
file computes this packing's total, so equality at unit cost as a stated total is not claimed.

## Audit 003 (2027-01-01)

**Audited.** The whole folder at main `4c3c7a5193e103c7817c23dcd93c54cb422a3c5f`, in
[audit 003](docs/audit_003.md). The claim table [audit_001_correspondence.jsonl](docs/audit_001_correspondence.jsonl)
now covers all 207 claims (ANM-001 to ANM-209): the 84 claims ANM-126 to ANM-209 gained records, and the
475 declaration entries of the old records were re-pinned (262 had moved by 1 to 8 lines). `InterfaceModes.lean`
was compiled and made a root of the core package in `lean4/lakefile.toml`; ANM-167 to ANM-173 are `LEAN_CORE`.
`GreedyAcquisition.lean` and `QuantitativeDuality.lean` were made roots of the Mathlib package in
`lean4/mathlib/lakefile.toml`. One sentence in section 6 of the paper was corrected ("Finding c amounts to a
linear program"). Audit 001 and audit 002 gained dated update notes; their texts are unchanged. The `levels/`
folder they link to was deleted on main the same day (commit `10299db5b`).

## 1.19 (2027-01-01)

**Added.** ANM-191 to ANM-209, from [GreedyAcquisition.lean](lean4/GreedyAcquisition.lean) (3,040 lines) and
[QuantitativeDuality.lean](lean4/QuantitativeDuality.lean) (1,043 lines), at main commit
[`cfd7a26fcd4b3867f1334e9eefdf41f464832a76`](https://github.com/dbccpage/omega_codex/blob/cfd7a26fcd4b3867f1334e9eefdf41f464832a76/atlas/000-ANOMALON/lean4/GreedyAcquisition.lean).
The paper's section 2 gains greedy acquisition and greedy removal, and section 3 gains quantitative duality
for rule systems. Greedy acquisition: greedy is optimal exactly under matroid exchange on hereditary
families (ANM-192) and exactly under strong exchange on accessible families, for all, nonnegative and
{0, 1} weights (ANM-193); bottleneck optimality is exactly bottleneck augmentation (ANM-194), a strictly
weaker property (ANM-195, ANM-200); greedy removal on upward-closed goals is optimal exactly under circuit
elimination of the minimal obstructions (ANM-196); the approximation factor is 1 + exchange deficiency
(ANM-197) and the ratio is unbounded without bottleneck augmentation (ANM-198); a finite decision and
witness procedure, countermodels and degenerate cases are ANM-199 to ANM-201. Quantitative duality: the
packing inequality in natural and rational form (ANM-203), least derivation cost (ANM-204), exact duality
when every rule has at most one non-start premise (ANM-205) or at most one premise (ANM-206), the
no-rational-advantage converse under equality for all costs (ANM-207), and the triangle countermodel system
with least costs 3 and 2 under its two named costs (ANM-208).

**Verification boundary.** Both files were read in full at the pin and their statements compared with the
rows when the rows were added; no `lake build` was run, no `#print axioms` output was run or checked, and
no axiom audit was performed. The eighteen result rows are therefore marked `LEAN_SOURCE`, not
`LEAN_MATHLIB`, although both files begin `import Mathlib`. Declaration census by text scan:
GreedyAcquisition.lean 168 declarations (75 public theorems or lemmas, 16 private helper lemmas), no
`sorry`, `admit` or declared axiom in the text, 22 `#print axioms` lines at the end of the file;
QuantitativeDuality.lean 73 declarations (41 theorems or lemmas, one of them a trivial `Iff.rfl`
restatement), no `#print axioms` lines.

**Not proved.** `KUnitNatPacking_isPacking` in QuantitativeDuality.lean: its proof text contains a
`sorry` (line 1038) and a placeholder tactic line. It is recorded as ANM-209, marked `DRAFT` and ‡, and no
claim in the paper rests on it. The packing side of duality for the triangle system is therefore not
established here.

**Not claimed.** Novelty. Greedy characterizations of matroids and greedoids and packing–covering duality
are classical subjects; no search for earlier work was made in this update. Neither file was cited in the
paper or the ledger before; ANM-069's `DirectedQuantitativeDuality.lean` is a different file and none of
its statements are carried over.

## 1.18 (2026-12-31)

**Proved.** ANM-182 to ANM-190 answer target 043. ANM-182 to ANM-186 come from
[DistanceToACommonAccount.lean](lean4/DistanceToACommonAccount.lean) ([PR 1937](https://github.com/dbccpage/omega_codex/pull/1937), where
they were numbered ANM-167 to ANM-171). The distance on cycles is exact for every consistent two-valued table, balanced or not. The
cycles decide the distance on a graph exactly when it has no K₄ minor. The smallest counterexamples have four variables, and five when balanced.

**Proved after that PR.** Its two open items. Balanced tables: the cycles decide the distance exactly when the graph has no K₅ minor
(ANM-187, ANM-188, [BalancedTablesWithoutK5.lean](lean4/BalancedTablesWithoutK5.lean)). Three or more values on a cycle: the distance is
(1 − c)/n, with c the common value of a packing and a cover (ANM-189), and zero-one covers are not enough (ANM-190,
[CycleDistanceFormula.lean](lean4/CycleDistanceFormula.lean)). All three files are roots of the Mathlib package.

**Checked.** `lake build` of the whole Mathlib package with Lean 4.35.0 and Mathlib v4.35.0 succeeds (9,099 jobs, exit 0), which also covers
AlmostSureSuccessUnseenState.lean from 1.17. `#print axioms` on the principal theorems of the three files gives at most `propext`,
`Classical.choice` and `Quot.sound`. The statement census and the Lean anti-pattern auditor report nothing on them. The formula of ANM-189
was compared with a linear-program solver on 600 random tables; that comparison is not part of the proof.

**Not proved.** An expression for c without an optimization, and whether zero-one covers suffice on a three-cycle.

**Not claimed.** Novelty. Cyclic systems, cut polytopes and weakly bipartite graphs are well studied; the sources named in the rows were
found in a search and not read in full. No second reader has compared the new rows with the statements.

## 1.17 (2026-12-31)

**Proved.** ANM-174 to ANM-181 answer target 038 from [AlmostSureSuccessUnseenState.lean](lean4/AlmostSureSuccessUnseenState.lean)
(3,000 lines, Mathlib v4.35.0), moved from `docs/responses/038_almost_sure_success_unseen_state.lean`
([PR 1939](https://github.com/dbccpage/omega_codex/pull/1939)) and now a root of the Mathlib package. It compiles with Lean 4.35.0
in about 20 seconds with no warnings. Every cited declaration has at most `propext`, `Classical.choice` and
`Quot.sound`, with no `sorryAx`. The statement census and the Lean anti-pattern auditor report nothing. The package build
was not run as a package; the file was compiled alone with the Mathlib revision the package pins.

**Answers.** Almost sure success depends only on which probabilities are zero, and is decided by a fixed point on sets of possible
states (ANM-175). The current set of possible states is not enough memory, a set with one subset of it is, and one family needs 2ⁿ
memory states (ANM-177, ANM-178). Limit sure success is strictly weaker than almost sure success and depends on the numbers
(ANM-179, ANM-180). The safety version and a procedure that returns the strategy are included (ANM-175, ANM-181).

**Limits stated in the rows.** Strategies are deterministic. The least memory in general is only bounded between two exponentials.
The threshold 1/2 for limit sure success is for one family; limit sure success is not decided in general.
No second reader has compared the rows with the statements.

**Not claimed.** Novelty: decidability of almost sure reaching under partial observation is known. What is added is the Lean proof.

## 1.16 — Interface modes

**Added.** The paper's section 5 and ledger ANM-167–173 describe product-mode covers,
lower bounds, disjoint covers, substitution, forests, partial maps and finite search in
[InterfaceModes.lean](lean4/InterfaceModes.lean), at main commit
[`79ac38c7251dfd2722c2469190904f4c055648ab`](https://github.com/dbccpage/omega_codex/blob/79ac38c7251dfd2722c2469190904f4c055648ab/atlas/000-ANOMALON/lean4/InterfaceModes.lean).
The Aleph note distinguishes the formal interface cost from an interpretation of acquisition.
ANM-159–166 are used on main; they are not reassigned here.

**Verification boundary.** The declarations were read against the source, but Lean and the
printed axiom dependencies were not independently run for this update. The seven additions
are marked `LEAN_SOURCE`; previous build and audit receipts are not extended to them. No
complexity or empirical claim is made.

## 1.15 (2026-12-31)

**Corrected.** ANM-134 to ANM-153 were compared with their Lean statements. No theorem is wrong. Two sentences were false as
worded (ANM-143 and ANM-147, the second also in the paper), and others left out a condition or said more than was proved.
ANM-162 now says that every target needs a weakest sound law. The list is in
[the review](docs/whats_under_aleph.md#j-review-of-the-files-added-on-30-and-31-december).

**Added.** [Fifteen next derivations](docs/whats_under_aleph.md#k-the-next-fifteen-derivations), none of them proved.

## 1.14 (2026-12-31)

**Proved.** ANM-159 to ANM-166 answer target 039, from the full
[LearningLawsFromRefutations.lean](lean4/LearningLawsFromRefutations.lean) (1,906 lines, core Lean only).
It builds unchanged, in 15 seconds, and is now a root of the core package. Every cited declaration has at most
`propext`, `Classical.choice` and `Quot.sound`, with no `sorryAx`. All targets, converses, countermodels and degenerate
cases of the prompt have a theorem. Each row was compared with its declaration.

**Limits stated in the rows.** The general criterion (ANM-160) and its computable version (ANM-164) re-encode a learner as
labels and vetoes and add little beyond its existence; the telltale and isolation forms are the informative ones. The
computable class is defined in the file, relative to the listing of cases. The bound on changes is proved for menus that are
finite up to mutual implication, not under the weaker condition of target 4. The ε version (ANM-166) is an instance of ANM-160.

**Not claimed.** Novelty: the results mirror learning from positive data (Gold 1967, Angluin 1980, Blum and Blum 1975,
Angluin 1988). ANM-112 stays open, because the law must be on a list given in advance.

**Links.** `docs/ANSWER.md` was renamed `docs/whats_under_aleph.md` on main; the three links to it now use the new name.

## 1.13 (2026-12-31)

**Proved.** ANM-154 to ANM-157: the pairs of files that audit 001 matched by reading are now joined by proofs.
ANM-158: reaching a final word is undecidable for one fixed rule set, on words over a finite set of marks closed under it.
[LevelClaims.lean](lean4/LevelClaims.lean) and [LevelClaimsMathlib.lean](lean4/LevelClaimsMathlib.lean) prove
CODA-01 to 11 and the induction under CODA-24, as stated in the [level notes](levels).

**Corrected.** The ten level notes, never audited before. Errors and their replacements are listed in
[audit 002](docs/audit_002.md). The header of `Acquisition.lean` claimed a termination proof for `execCegarHS`;
the proof is for `acquire`. A second reading of every ledger row found sentences that audit 001 had passed
and that said more than, or something other than, their theorems. They are listed in audit 002.

**Repaired.** Aleph's default build target. The six fragments say at their top that they do not compile.
The core package on main did not build, because an import of `SettledDemands` was lost in a merge; it is back.

**Not changed.** ANM-112, 115 and 116 stay open. This version answers no target.

**Merged with 1.11 and 1.12.** Both changed the same files on main first. The import of `SettledDemands`
that this version restored was restored there too, and ANM-126 to ANM-153 keep their numbers. Section N follows
section M in the ledger. The new rows of 1.11 and 1.12 were not part of the second reading.

## 1.12 (2026-12-31)

**Proved.** Six files from [PR 1928](https://github.com/dbccpage/omega_codex/pull/1928) answer targets 029, 030, 031,
033, 037 and 040: [InvariantLanguageCompleteness](lean4/InvariantLanguageCompleteness.lean) (ANM-142, 143),
[AlternationDepthOfGoals](lean4/AlternationDepthOfGoals.lean) (ANM-144, 145),
[TwoSidedRepairCertificates](lean4/TwoSidedRepairCertificates.lean) (ANM-146, 147),
[ConsistencyOrderOfAHypergraph](lean4/ConsistencyOrderOfAHypergraph.lean) (ANM-148, 149),
[AnytimeFalseDiscoveryControl](lean4/AnytimeFalseDiscoveryControl.lean) (ANM-150, 151) and
[MissingEquation](lean4/MissingEquation.lean) (ANM-152, 153). Sections 2, 3, 6, 7 and 8 gain a sentence or paragraph each,
and the paragraph on target 031 no longer calls the whole question open.

**Repaired.** None of the six built as committed. Fixes, none of which changes a statement:
a Markdown fence around InvariantLanguageCompleteness; binders and `#print` lost in pasting AlternationDepthOfGoals
(`fun_`, `h_ _`, `depthCode_le_iff_ _`, `# print`) and one induction hypothesis applied to the wrong arguments there; and
Mathlib v4.35.0 drift in all six (`Quotient.exact` and `.sound` by eta, `simp` and `omega` steps, the `Encodable.decode`
argument, `0 : Fin (arity map)`, `..` arguments, `change` steps that need `balance initial = 0`). All six are now roots of the
[Mathlib package](lean4/mathlib/lakefile.toml) and build with `lake build`. `#print axioms` on every cited declaration gives at most
`propext`, `Classical.choice` and `Quot.sound`.

**Not recorded.** [LearningLawsFromRefutations](lean4/LearningLawsFromRefutations.lean) (target 039) holds only its
39 `#print axioms` lines; it is listed with the fragments until the full file is added.

**Not claimed.** Novelty for the binary case of ANM-147 (2-SAT), the ear case of ANM-148 (acyclic hypergraphs) and
the decision procedure of ANM-152 (congruence closure). For the rest the literature was not searched.

**Links.** Links to documents removed in PR 1928 point to their last revision.

## 1.11 (2026-12-31)

**Proved.** [lean4/CircularContracts.lean](lean4/CircularContracts.lean): ANM-134 to ANM-141, the answer to
target 035. Section 6 gains one paragraph. Built with `lake build AnomalonV000` (Lean 4.35.0, no Mathlib);
axioms at most `propext`, `Classical.choice` and `Quot.sound`, and none for `circular_rule`.

**Found in the prompt.** The premise "the promises of the others lie inside the assumption", read as sets of
traces, does not support the rule from three components on, even for nonempty safety promises
(`premise_rule_breaks_three`). So part 035.02 is false as worded for more than two components. The rule is
proved with the premise on prefixes, and the class is determined exactly for both readings. The prompt says that
targets 2 to 4 were not found in this form. Close relatives of 3 and 4 are in Namjoshi and Trefler (2010).

**Repaired.** The merge of [PR 1927](https://github.com/dbccpage/omega_codex/pull/1927) had dropped the import of
`SettledDemands`, and `lake build AnomalonV000` failed. It had also dropped ANM-126 to ANM-128, their paragraph
and entry 1.9. All are back as they were in [PR 1926](https://github.com/dbccpage/omega_codex/pull/1926).

**Not claimed.** Novelty for any of ANM-134 to ANM-141. Maier (2003) was found and not read.

## 1.10 (2026-12-31)

**Proved.** [lean4/TerminationUnderRevision.lean](lean4/TerminationUnderRevision.lean): ANM-129 to ANM-133, the
answer to target 032. Section 7 gains one paragraph and its "Keep going" row changes. Built with
`lake build AnomalonV000` (Lean 4.35.0, no Mathlib); axioms at most `propext`, `Classical.choice` and
`Quot.sound`, and none for `ends_iff_finite_cover`.

**Found in the prompt.** Part 032.05 asks that menu steps, projected to menus, end. Then every run ends and
there is no condition to find (`ends_of_projected_menus`). The countermodel of 032.01 needs the weaker reading of the
main prompt, that menu steps end when nothing else happens. The theorem uses neither.

**Not claimed.** Novelty for ANM-129. For ANM-130 to ANM-133 the literature was not searched in depth.

## 1.9 (2026-12-31)

**PROVED.** [SettledDemands](lean4/SettledDemands.lean) and the
[bridge to ANM-023](lean4/AnomalonV000.lean) support ANM-126 through ANM-128. Section 7 covers
the two endpoints, transcript lower bound and changes of report. Section 3 separates the adaptive
example from the OR lower bound. The [review](docs/whats_under_aleph.md) gives the active pair cost by hand,
the limits of transfer and the AlephIR replay decision. Apeiron gains the suffix example.

**CHECKED.** Lean 4.35.0 core builds and the [axiom audit](lean4/AxiomAudit.lean) passed.
The additions use at most `propext`, `Classical.choice` and `Quot.sound`.

## 1.8 (2026-12-30)

**Audited.** Every ledger sentence was compared with the elaborated type of each declaration it cites.
[docs/audit_001.md](docs/audit_001.md) lists 32 findings, and
[its table](docs/audit_001_correspondence.jsonl) gives the types and axioms for each claim.

**Corrected.** ANM-001, 026, 034, 044, 047, 062, 064, 066, 072, 074, 079, 086, 102, 103, 105 and 110 have new
sentences. ANM-002, 009, 041, 045, 082, 101 and 104 have new terms or citations. The earlier wording is in the table.

**Proved.** [AuditRepairs.lean](lean4/AuditRepairs.lean) holds the statements the corrected sentences need, with
countermodels to the old ones. [CoreFinsetBridge.lean](lean4/CoreFinsetBridge.lean) derives the `Finset`
obstruction theorems from the core. `optAdvStrategy_forces_value` completes ANM-072.

**Repaired.** 23 Lean files that did not compile. 29 did not, and the paper said 19. The Mathlib files have a
package in [lean4/mathlib](lean4/mathlib). Six fragments cannot be recovered.

**Added.** ANM-121 to ANM-125. A table in section 7 of what each step from a failure to a repair rests on.
[Fifteen prompts](https://github.com/dbccpage/omega_codex/blob/7912deb208/atlas/000-ANOMALON/docs/prompts/campaign_029_043.md), targets 029 to 043.

**Corrected in review.** Section 7 called an implication open that this project refutes: hitting every
obstruction of an unprotected goal does not give a protected repair. The new theorem
`hitting_unprotected_obstructions_gives_no_protected_repair` states it for every capability set. ANM-066 said that
new capabilities only remove obstructions. Minimality can change, as `minimal_obstruction_can_be_new` shows.

**Not changed.** `dag/derivation_dag.json` has no Anomalon nodes, so no DAG status depends on these corrections.

## 1.7 (2026-12-30)

**Proved.** [lean4/ReusablePreconditions.lean](lean4/ReusablePreconditions.lean)
works target 028 (reusable proof preconditions): claims ANM-117 to ANM-120, from
corpus claims `C06-100`, `C06-115`, `C06-125`, `C07-050`, `C07-056` (in part) and
`C15-117`. Section 8 gains one paragraph.

**Corrected.** A comment in `AnomalonTransfer.lean` said the `twice` argument is
reusable "precisely" where a left identity can be supplied. It is enough, not
needed (`C15-117`).

**Not done.** `C07-051` (a schema with a universal validity proof, from tapes) is
covered only by listing cases on a finite set. `C07-052`, `C07-053` and `C07-054`
belong to other families (invalidity witnesses, global libraries, regret bounds)
and are untouched. `C07-055` is a list of adopted restrictions with nothing to prove.

## 1.6 (2026-12-30)

**Built in.** The two reports in `foundations/to_review` are worked into section 8
of the paper and claims ANM-106 to ANM-116.

**Proved.** [lean4/SeparatorBoundary.lean](lean4/SeparatorBoundary.lean) replaces a
file the correction report cited and never deposited. Its results hold for every
horizon, where the report had 16 and 17. ANM-111 moves from draft to proved.
ANM-113 and ANM-114 are new. The report only asserted ANM-114.

**Moved.** `AnomalonHypothesis.lean` and `AnomalonTrees.lean` are in
[lean4](lean4/README.md) and part of `lake build`. The second gained a namespace.

**Not taken.** The replacement passages the reports wrote for the old foundation
question, since that text is no longer here. Their content is in section 8.

**Removed.** The `foundations` folder. The reports, the driver script and its run
records remain [in Git history](https://github.com/dbccpage/omega_codex/tree/7a6762198d/atlas/000-ANOMALON/foundations/to_review).

## 1.5 (2026-12-30)

**Moved.** `CHANGE_REGISTER.md` is now [docs/change_register.md](https://github.com/dbccpage/omega_codex/blob/d00f6a4d38/atlas/000-ANOMALON/docs/change_register.md).

**Links.** The recovery records and essay folder were moved or removed outside
this log. Links now point at `docs/` or at Git history.

## 1.4 (2026-12-30)

**Moved.** `foundations/AnomalonTransfer.lean` is now
[lean4/AnomalonTransfer.lean](lean4/AnomalonTransfer.lean) and part of
`lake build`. It was kept because it holds the only copy of `tagged_iff`
(ANM-050). The content is unchanged.

**Removed.** `hidden_chord_square.md`, a redirect note. Its material is in
[ANA-012-LGGR](../ANA-012-LGGR/paper.md), Volume IX, Stages A to D.

## 1.3 (2026-12-30)

**Moved.** The 31 Lean files of `foundations/recovered_mathematics` are flat in
[lean4](lean4/README.md), in PascalCase with number prefixes dropped
(`001_RepresentationAndDemand` is now `RepresentationAndDemand`, `check_claims`
is `CheckClaims`). The `Recovery/` subfolder and its Lake files merged into
lean4's. Declaration names are unchanged. `lake build`, `check_phase2.py` and
`check_coverage.sh` pass. Receipts and ledgers keep the old names they recorded.

## 1.2 (2026-12-30)

**Moved.** All v000 Lean is now flat in [lean4](lean4/README.md), and the two
v000 documents are in [docs](https://github.com/dbccpage/omega_codex/blob/24f26bfd9f/atlas/000-ANOMALON/docs/README.md). `anomalon_v000/` is gone.
Module imports lost the `AnomalonV000.` prefix; declaration names are unchanged.
`lake build` passes (23 jobs) and the axiom audit shows no `sorryAx`. The 18
Mathlib files and `OnlineMemory.lean` still do not compile.

## 1.1 (2026-12-30)

**Merged.** The v000 paper, claim ledger and change log are folded into
[paper.md](paper.md), [paper_claim_ledger.md](paper_claim_ledger.md) and this
log, and the three v000 copies are removed. Git history keeps them. The v000
Lean and docs stay where they are. No claim or status changed.

## 1.0 (2026-12-30)

**Moved.** `experiments/.0_project_anomalon_codename_woland` became
`atlas/000-ANOMALON` with `git mv`. The old folder is gone.

**Deleted.** `aleph_slow_walk/` (44 files), on request. It held a review driver,
its prompt and tests, `inventory.csv`, and copies of Aleph modules.
`AnomalonHypothesis.lean` and `AnomalonTrees.lean` had identical copies in
`foundations/to_review/`. Everything remains in Git history before this change.
The test of `build_aleph_tree.py` no longer loads the deleted `review.py`.

**Added.** [paper.md](paper.md), [paper_claim_ledger.md](paper_claim_ledger.md)
with 110 claims, and this log. Claim numbers up to ANM-048 are kept from v000.

**Folders.** Added `code/`, `code/tests/`, `docs/` and `lean4/`, each with a
short README. No Lean file has moved into `lean4/` yet.

**Path repairs.** `check_phase2.py` reads pinned sources at their old paths in
history. Two tests and `atlas/llms.txt` point at the new folder. Census pins and
receipts that record old paths are left as written.

**Checked on this move (Lean 4.35.0).**

| Check | Result |
|---|---|
| `lake build` in `anomalon_v000/lean` and its axiom audit | Pass |
| `AnomalonTransfer`, `AnomalonHypothesis`, `AnomalonTrees` | Pass |
| `check_phase2.py`, `check_coverage.sh` | Pass |
| 18 files importing Mathlib, against Mathlib v4.35.0 | All fail |
| `OnlineMemory.lean` | Fails |

**Not done.** No Lean source was repaired. No DAG node, status or atlas
documentation file was changed. Links from claims to DAG nodes were matched by
reading statements. The essays and merged dumps were not audited. The draft
note cites `SeparatorBoundary.lean`, which is not in the repository.

# Earlier entries from the v000 log

The file names in these entries are the v000 copies of that time.

## v0.2.0 — Bounded Gluing, Sure Winning, and CM33

- Reconciled the checkpoint with the Fugu 001–006 integration and kept both sets of declarations in the package and axiom audit.
- Checked separator pruning, a finite-domain binary CSP solver for supplied decompositions, ranked belief rollout, conditional finite FDP bounds, and the CM28 rewriting reduction and decidable fragment.
- Recorded the canonical SymbolGame wire decoder, sign criterion, and nested-comment hunter regression.
- Located the seven CM27 records at the pinned Anomalon revision, verified their digests, and recomputed the token totals and lexical counts. Recorded semantic acceptance as an open measurement.

## v0.1.0 (2026-12-28) — Initial Verified Formalization Pass

- **Isolated branch:** `anomalon/v000-formalization` (branched from `3530d12362`, containing committed pass-1 commit `cadf195c021cbc5bb5897ba9043978b64ba6c294`).
- **Pass-1 audit recorded:** Checked `anomalon_v000/lean/001_monotone_acquisition.lean` against narrowed Mathlib `v4.36.0` imports (`task-117`, exit `1`). Recorded 5 elaboration defects (lines 337, 366, 368, 370, 468), 4 theorems polluted by `sorryAx`, and 7 Mathlib duplications. Preserved `anomalon_v000/lean/001_monotone_acquisition.{lean,md}` untouched as historical evidence.
- **Deduplication against Aleph:** Cross-referenced canonical owners in `fm/lean/Aleph/` (`Aleph.Obstruction`, `Aleph.Refinement`, `Aleph.Discovery.Pfp.FutureTable`, `Aleph.Discovery.Pfp.OperadicInterface`, `Aleph.Discovery.Pfp.DetectorCustody`, `AlephCore.*`, `Anomalon.Interaction`) rather than re-formalizing them.
- **Hermetic Lean 4.35.0 package created (`anomalon_v000/lean/AnomalonV000/`):**
  - `Init`-only, zero Mathlib, `autoImplicit = false`.
  - Shared core `AnomalonV000/Core.lean` compresses `BitSet n`, finite extrema, exact `QFrac` rationals, Galois polarity (`F308`/`F421`), and executable least fixed-point engine `lfpFin`.
  - Repaired and extended `AnomalonV000/Acquisition.lean` (all `F305` theorems with zero `sorryAx`, constructive `exists_maximal_infeasible_superset_dec`, executable `execObstructions`/`execMinCostHittingSet`/`execCegarHS`, `F306`, `F356`, `F362`, `F363`, `F367`, `F369`, `F376`, Helly-3 `D4`).
  - Added 7 extension modules covering all 12 requested areas:
    - `DirectedAdversarialRepair.lean` (`F313`–`F316`, `F320`–`F322`, `F340`, `F341`, `F358`)
    - `GenerativeAndConservative.lean` (`F353`, `F355`, `F365`–`F367`, `F371`, `F383`, `F386`, `F387`, `F392`, `CM43`)
    - `ContextualRewritingAndTapes.lean` (`F318-S6`, `F336`, `F337`, `F346`, `F360`, `F361`, `F388`–`F391`, `F414`–`F416`, `F483`, `CM24`)
    - `CertifiedLearning.lean` (`F424`–`F427`, `F431`, `F445`, `F449`–`F454`)
    - `OperadsAndAntibodies.lean` (`F406`, `F420`, `F423`, `F501` fixing `CM33`(a), `F502`, `AB168`)
    - `StructuralRecognition.lean` (`F482`, `F485`–`F487`, `F489`, `F493`, `F494`, `F497`, `F498`, `CM22`, `CM25`–`CM27`)
    - `CompositionalGeneration.lean` (`F488`, `F491`, `F492`, `F500`, `F503`–`F507`, `CM29`–`CM32`)
  - Added root aggregator `AnomalonV000.lean` and axiom audit script `AnomalonV000/AxiomAudit.lean`.
- **Eliminated 5 tautological or overly thin declarations before final audit:**
  1. `CertifiedLearning.certified_transition_invariant` (`F449`): replaced `Iff.rfl` with induction over `RStar` reflexive-transitive closure.
  2. `ContextualRewritingAndTapes.futureObsEq_coarsest` (`F389`) and `boundary_subadditivity` (`F415`/`F483`): replaced with Myhill–Nerode factoring proof (`runObs_factor`) and triangle inequality over `ComposableCost` / `IsMinCost`.
  3. `StructuralRecognition.dispatch_sound_of_kernel` (`F486`) and `cm26_nonunique_min_context` (`CM26`): replaced with executable `dispatchTable` exact iff and concrete 2×2 integer matrix orthogonality/unit-determinant proofs (`orthogonal2x2_det_sq_eq_one`, witnesses `(1,0,0,-1)` and `(1,1,0,1)`).
  4. `CompositionalGeneration.f491_monotone_coverage` (`F491`) and `f506_revision_can_shrink_coverage` (`F506`): replaced with concrete `CoversFrom` word-execution definitions and proofs on `[succ, double]` vs `[double]`.
  5. `OperadsAndAntibodies.two_signal_sound_iff` (`F423`): replaced currying equivalence with constructive Boolean false-positive disjointness plus `f423_individually_unsound_jointly_sound` witness on `Fin 3`.
- **Verification completed:** `lake build` exits `0` (12 jobs, zero warnings); `AxiomAudit.lean` exits `0` across `141` declarations (`35` zero-axiom, `25` `[propext]`, `49` `[propext, Quot.sound]`, `32` `[propext, Classical.choice, Quot.sound]`, `0` `sorryAx`, `0` custom axioms). See `anomalon_v000/docs/verification_receipts.md`.
- **Deferred:** Companion offline Rust verification crate (`anomalon_v000/code/`, never created) skipped per user directive (`skip rust code for now`).
- **Docs added:** `paper.md`, `paper_claim_ledger.md`, `paper_change_log.md`, `anomalon_v000/docs/coverage_ledger.md`, `anomalon_v000/docs/verification_receipts.md`.



## 2027-01-01 — Two Rules consolidation (TRC)

- TRC consolidation (2027-01-01): appended the Two Rules consolidation section to `paper.md` and TRC rows to `paper_claim_ledger.md`. R1/R2 unchanged; certify/refuse/suspend separated from mathematical moves; exhaustiveness stays OPEN. Canonical owner: ANA-000-ALEPH / `fm/lean/Aleph/TwoRulesConsolidation.lean`. No existing claim changed or removed.

## 2027-01-01 — TRC repair (PR #1979 review)

- TRC repair (2027-01-01, PR #1979 review): the demand-change bullet in `paper.md` scoped to what TR-017 mechanizes (changed demand, same carrier); the carrier/legal-operations/coverage extension is identified as the TRC-C02 custody convention, not a theorem. Repeated TRC header block compressed to a pointer to ANA-000-ALEPH.
