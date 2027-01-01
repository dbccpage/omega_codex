# Audit 001 of Anomalon

**AuthorityEffect:** None. **Date:** 2026-12-30. **Verdict:** pass with explicit limitations.
**Evidence:** [claim table](audit_001_correspondence.jsonl) · **Follow-up:** [fifteen prompts](https://github.com/dbccpage/omega_codex/blob/a98186ae39/atlas/000-ANOMALON/docs/campaign_029_043.md) · [repairs of the open findings, 2026-12-31](audit_002.md)

Every sentence of the [claim ledger](../paper_claim_ledger.md) was compared with the elaborated type of each
declaration it cites. This page lists what was wrong, what was repaired and what is still open.

## Scope and revisions

| Item | Revision |
| --- | --- |
| Base of this work | `b84017a30d` |
| Anomalon as named in the request | `b6224bb001` |
| Apeiron | `8bd6702ebc` |
| AlephIR | `adb3cc82d4` |
| Workflow `auto-oe-autop` | `f8dc2c6435` |

Repairs were made against the base, not against the named revisions. Toolchain: Lean 4.35.0, Mathlib v4.35.0,
Cargo 1.100.1, Python 3.13.18, Linux x86-64.

The ten notes in [levels](../levels) were moved here from CODA by another change (#1886) while this audit ran. They are not
covered: no ledger claim cites them.

## Before and after

| | Before | After |
| --- | ---: | ---: |
| Claims in the ledger | 118 | 123 |
| Claims with a compiled Lean proof behind them, by the ledger's own status | 103 | 120 |
| Claims resting on files that do not compile | 12 | 0 |
| Sentence and cited theorem agree | 81 | 118 |
| Sentence stronger than the proof, other than the proof, or false | 24 | 0 |
| of these, false at least in part | 4 | 0 |
| of these, cited theorem empty | 2 | 0 |
| Sentence weaker than the proof | 1 | 0 |
| Agreement in part, stated as such | - | 2 |
| Open or draft | 3 | 3 |
| Not listed though proved | 5 | 0 |
| Files that do not compile | 29 | 6, listed, uncited |

A second reading on 2026-12-31 found more sentences that this table counts as agreeing. They are listed in
[audit 002](audit_002.md).

The 9 claims missing from the "before" column rested on files that did not compile, so agreement could not be judged.
The two partial cases are ANM-041, which mixes Lean with Python, and ANM-104, where two of six checks are illustrations.
"Agree" is a reader's judgment made against the types in the table. No tool here can certify it.

## Findings

| Finding | Severity | Claim or file | Kind |
| --- | --- | --- | --- |
| [AUD-001] 001 | MAJOR | ANM-001 | sentence true, cited theorem weaker |
| [AUD-002] 002 | MINOR | ANM-002 | sentence true, cited theorem weaker |
| [AUD-003] 003 | MAJOR | ANM-009 | cited theorem says something else |
| [AUD-004] 004 | MAJOR | ANM-064 | missing hypothesis |
| [AUD-005] 005 | MAJOR | ANM-066 | false in part |
| [AUD-006] 006 | MAJOR | ANM-074 | empty law |
| [AUD-007] 007 | BLOCKER | ANM-047 | hypotheses cannot hold |
| [AUD-008] 008 | MAJOR | ANM-044 | hidden hypothesis too strong |
| [AUD-009] 009 | MAJOR | ANM-079 | sufficient condition stated as necessary |
| [AUD-010] 010 | MAJOR | ANM-103 | cited theorem says something else |
| [AUD-011] 011 | MAJOR | ANM-105 | false as worded |
| [AUD-012] 012 | MAJOR | ANM-102 | false in part |
| [AUD-013] 013 | MINOR | ANM-026 | witness cited for a general claim |
| [AUD-014] 014 | MINOR | ANM-086 | half of the sentence uncited |
| [AUD-015] 015 | MINOR | ANM-101 | half of the sentence uncited |
| [AUD-016] 016 | MINOR | ANM-082 | bound off by one |
| [AUD-017] 017 | MINOR | ANM-034 | "smallest" for "minimal" |
| [AUD-018] 018 | MINOR | ANM-045 | term missing from the sentence |
| [AUD-019] 019 | MINOR | ANM-062 | underclaimed |
| [AUD-020] 020 | MAJOR | ANM-072 | one side missing |
| [AUD-021] 021 | MINOR | ANM-104 | illustrations counted as results |
| [AUD-022] 022 | MAJOR | ANM-041 | false negative in a checker |
| [AUD-023] 023 | BLOCKER | lean4/ | files outside the build |
| [AUD-024] 024 | MAJOR | SharpCHSHSeparation | false statement in an uncompiled file |
| [AUD-025] 025 | MINOR | ANM-121 to ANM-124 | results missing from the ledger |
| [AUD-026] 026 | MAJOR | ANM-005, ANM-006 | one result, two developments |
| [AUD-027] 027 | MINOR | lean4_anti_pattern_auditor.py | checker with its own weaker parser |
| [AUD-028] 028 | MINOR | ANM-007, ANM-087 | citations missing |
| [AUD-029] 029 | MINOR | anti_skill_catalog.v1.json | stale generated file |
| [AUD-030] 030 | MAJOR | fm/lean/Aleph | outside this scope |
| [AUD-031] 031 | MINOR | ANM-047 | result exists elsewhere, not linked |
| [AUD-032] 032 | MINOR | ANM-110 | wording disagrees with the paper |

### Id: "aud-001" AUD-001 · ANM-001

MAJOR, sentence true, cited theorem weaker. Class before: `LEAN_WEAKER`.

- **Evidence.** `closed_pair_iff` concludes one implication in spite of its name.
- **Consequence.** The fixed-point half of the sentence had no proof behind it.
- **Repair.** `closed_pair_iff_maximal_rectangle`, `closed_pair_iff_fixed`. The old name stays.
- **Verification.** Axioms: none.
- **Limitation.** None known.

### Id: "aud-002" AUD-002 · ANM-002

MINOR, sentence true, cited theorem weaker. Class before: `LEAN_WEAKER`.

- **Evidence.** `lfpFin_is_fixed` also asks for F to be extensive.
- **Consequence.** The sentence says monotone. The extra term excluded ordinary closure steps such as rule application without seeds.
- **Repair.** `lfpFin_isLeastFixed_of_mono` drops the term.
- **Verification.** propext, Quot.sound.
- **Limitation.** Finite sets. The infinite case is ANM-043.

### Id: "aud-003" AUD-003 · ANM-009

MAJOR, cited theorem says something else. Class before: `DIFFERENT_PROPOSITION`.

- **Evidence.** The cited theorem compares two argmin conditions and never mentions minimal sets.
- **Consequence.** The claim had no support.
- **Repair.** `cheapest_is_minimal`, and `zero_cost_cheapest_not_minimal` as the countermodel at cost zero.
- **Verification.** Compiles, standard axioms.
- **Limitation.** None known.

### Id: "aud-004" AUD-004 · ANM-064

MAJOR, missing hypothesis. Class before: `PARTIAL`.

- **Evidence.** Take a goal that nothing satisfies. Every capability is then necessary and none is an obstruction on its own.
- **Consequence.** The equivalence fails in the degenerate case.
- **Repair.** Terms added to the sentence. `necessary_iff_obstruction` proves it, `necessary_without_obstruction` keeps the failure.
- **Verification.** Compiles, standard axioms.
- **Limitation.** None known.

### Id: "aud-005" AUD-005 · ANM-066

MAJOR, false in part. Class before: `REFUTED`.

- **Evidence.** For reachability, every negative obstruction after a new edge was already one before it (`reachability_obstructions_only_shrink`). Minimality can change: with no edges `{s}` is minimal, and after the edge from s to u the minimal one is `{s, u}` (`minimal_obstruction_can_be_new`). The cited theorem changes the goal between its two halves.
- **Consequence.** "A new capability can create a new obstruction" is false for reachability when every obstruction counts, and true when only minimal ones are listed.
- **Repair.** Sentence corrected. `nonmonotone_goal_new_obstruction` shows where the effect is real.
- **Verification.** Compiles, standard axioms.
- **Limitation.** The exact class of goals with the effect is target 030.

### Id: "aud-006" AUD-006 · ANM-074

MAJOR, empty law. Class before: `VACUOUS`.

- **Evidence.** `ProtectedPath` is a proposition. The three laws equate two proofs of it, which holds for any definition of composition.
- **Consequence.** The laws carried no information about paths.
- **Repair.** `Trace` keeps its steps. `comp_assoc`, `id_comp`, `comp_id`, `length_comp`; `not_subsingleton` shows the laws are not empty and `nonempty_iff` ties the type to the old one.
- **Verification.** Compiles. Now caught by AP_LN_006.
- **Limitation.** None known.

### Id: "aud-007" AUD-007 · ANM-047

BLOCKER, hypotheses cannot hold. Class before: `VACUOUS`.

- **Evidence.** `hdiag` asks for a code for every function `Code → Bool`. `diag_hypothesis_unsatisfiable` refutes it, and `classical_reach_decider` shows the old conclusion is false.
- **Consequence.** Two undecidability corollaries said nothing. The reduction from halting itself is sound.
- **Repair.** `reach_not_in_class_of_halting` names the class of functions and asks that it be closed under the encoding.
- **Verification.** Compiles. Now caught by AP_LN_008.
- **Limitation.** That halting is outside the computable functions is a term here. Aleph has the result for one fixed rule set, see AUD-031.

### Id: "aud-008" AUD-008 · ANM-044

MAJOR, hidden hypothesis too strong. Class before: `PARTIAL`.

- **Evidence.** `beliefWinSure_ranked_reaches_goal` assumes one observation stream that fits every belief and action. `stream_term_fails_on_probeGame` shows that the file's own example has no such stream.
- **Consequence.** The theorem did not apply to games where observations tell states apart.
- **Repair.** `play_reaches_goal` and `winning_belief_plays_to_goal` let the environment choose states and assume nothing about observations.
- **Verification.** Compiles, standard axioms.
- **Limitation.** Finite games. No probabilities.

### Id: "aud-009" AUD-009 · ANM-079

MAJOR, sufficient condition stated as necessary. Class before: `REFUTED`.

- **Evidence.** Two states in one class, target one of them, one operation that swaps them. The answer is readable and the target is half a class (`readable_target_not_saturated`).
- **Consequence.** "Only when" is false.
- **Repair.** `readable_for_all_seeds_iff` gives the exact term.
- **Verification.** Compiles, standard axioms.
- **Limitation.** Quantified over all seed sets at once. One fixed seed set needs less.

### Id: "aud-010" AUD-010 · ANM-103

MAJOR, cited theorem says something else. Class before: `DIFFERENT_PROPOSITION`.

- **Evidence.** The cited theorem is one fixed table of votes and holds no certificate check.
- **Consequence.** The claim had no support in general form.
- **Repair.** `certificate_beats_any_vote`, `no_vote_rule_is_sound`.
- **Verification.** Compiles, standard axioms.
- **Limitation.** Soundness of the certificate check is a term.

### Id: "aud-011" AUD-011 · ANM-105

MAJOR, false as worded. Class before: `REFUTED`.

- **Evidence.** Integers: each upward set has at most one minimal member, and 0, -1, -2, ... never increases (`int_finite_minima_not_wqo`).
- **Consequence.** "Finitely many minimal members" does not say that the members cover the set.
- **Repair.** Sentence now says covered by finitely many members, which the cited theorem states.
- **Verification.** Compiles, standard axioms.
- **Limitation.** None known.

### Id: "aud-012" AUD-012 · ANM-102

MAJOR, false in part. Class before: `REFUTED`.

- **Evidence.** A replayed true positive raises the support count (`true_positive_replay_counts`).
- **Consequence.** "Replaying duplicated events does not change the gate" holds only for false positives. A client that replays true positives can keep a gate open.
- **Repair.** Sentence restricted. Countermodel kept.
- **Verification.** Kernel computation with `decide`.
- **Limitation.** The gate itself is unchanged: whether to drop repeats is a design choice for its owner.

### Id: "aud-013" AUD-013 · ANM-026

MINOR, witness cited for a general claim. Class before: `PARTIAL`.

- **Evidence.** The cited theorem removes one two-element cycle.
- **Consequence.** General claim, single example.
- **Repair.** `unfounded_not_supported` covers any set without grounds whose rules all lean on the set.
- **Verification.** Compiles, standard axioms.
- **Limitation.** None known.

### Id: "aud-014" AUD-014 · ANM-086

MINOR, half of the sentence uncited. Class before: `PARTIAL`.

- **Evidence.** Nothing cited gives the cost of naming a point.
- **Consequence.** Half of the claim had no support.
- **Repair.** `choosing_costs`, for codes of fixed length.
- **Verification.** Compiles, standard axioms.
- **Limitation.** Average length is not covered.

### Id: "aud-015" AUD-015 · ANM-101

MINOR, half of the sentence uncited. Class before: `PARTIAL`.

- **Evidence.** The constant-verdict half was not cited.
- **Consequence.** Half of the claim had no support.
- **Repair.** `transitive_constant`.
- **Verification.** Compiles, standard axioms.
- **Limitation.** None known.

### Id: "aud-016" AUD-016 · ANM-082

MINOR, bound off by one. Class before: `LEAN_WEAKER`.

- **Evidence.** The file did not compile and its bound was not strict.
- **Consequence.** "Fewer rounds than states" was not what the file said.
- **Repair.** File repaired and the strict bound proved.
- **Verification.** Compiles with Mathlib v4.35.0.
- **Limitation.** None known.

### Id: "aud-017" AUD-017 · ANM-034

MINOR, "smallest" for "minimal". Class before: `OVERCLAIMED`.

- **Evidence.** The two minimal signature sets in the witness differ in size, so they are not both smallest.
- **Consequence.** Minimal under inclusion was reported as least in size.
- **Repair.** Sentence corrected.
- **Verification.** Read against the elaborated type.
- **Limitation.** Whether smallest signature sets or contexts are unique is not addressed.

### Id: "aud-018" AUD-018 · ANM-045

MINOR, term missing from the sentence. Class before: `PARTIAL`.

- **Evidence.** The mean runs over sequences whose gate stayed active.
- **Consequence.** A reader could take a conditional mean for an unconditional one.
- **Repair.** Term added.
- **Verification.** Read against the elaborated type.
- **Limitation.** No unconditional bound. The first-support example rules out the same one.

### Id: "aud-019" AUD-019 · ANM-062

MINOR, underclaimed. Class before: `LEAN_STRONGER`.

- **Evidence.** `canonical_realizes` needs no antichain. Only exact equality with the minimal family does.
- **Consequence.** The paper asked for more than the result needs.
- **Repair.** Sentence strengthened.
- **Verification.** Read against the elaborated type.
- **Limitation.** None known.

### Id: "aud-020" AUD-020 · ANM-072

MAJOR, one side missing. Class before: `PARTIAL`.

- **Evidence.** The adversary side was a potential function with no play attached, in a file that did not compile.
- **Consequence.** "Matching strategies for both sides" had one side.
- **Repair.** File repaired. `optAdvStrategy_forces_value`: every finished play against the adversary's positional strategy costs at least the value.
- **Verification.** propext, Classical.choice, Quot.sound.
- **Limitation.** Finite games.

### Id: "aud-021" AUD-021 · ANM-104

MINOR, illustrations counted as results. Class before: `PARTIAL`.

- **Evidence.** `cm19_3` reduces to False → False and `cm19_6` is elementary. Five of the six were cited.
- **Consequence.** Two of six checks have little formal content.
- **Repair.** Terms say so and all six are cited.
- **Verification.** Read against the elaborated type.
- **Limitation.** The two illustrations are not strengthened.

### Id: "aud-022" AUD-022 · ANM-041

MAJOR, false negative in a checker. Class before: `PARTIAL`.

- **Evidence.** After `r"\"` the scanner believed it was still inside a string and skipped a `sorry` on the next line. Lean reports two, the scanner one.
- **Consequence.** A file with an unfinished proof could pass.
- **Repair.** The scanner reads raw strings. Two regression tests fail on the old code.
- **Verification.** 14 scanner tests pass.
- **Limitation.** The scanner reads text. `#print axioms` remains the stronger check.

### Id: "aud-023" AUD-023 · lean4/

BLOCKER, files outside the build.

- **Evidence.** 29 of 86 Lean files failed when compiled from source. The paper said 19. No target named them, so `lake build` was green.
- **Consequence.** 12 claims rested on them.
- **Repair.** 23 repaired and given a target. Duplicate pasted drafts removed from three files; the later complete draft was kept.
- **Verification.** `lake build`: 60 jobs and 9072 jobs, exit 0.
- **Limitation.** Six are fragments whose definitions are in no revision. Nothing cites them.

### Id: "aud-024" AUD-024 · SharpCHSHSeparation

MAJOR, false statement in an uncompiled file. Class before: `REFUTED`.

- **Evidence.** The signaling table was said to win 2. It wins 3.
- **Consequence.** A false equation was invisible because the file never compiled.
- **Repair.** Statement corrected and proved.
- **Verification.** Compiles with Mathlib v4.35.0.
- **Limitation.** None known.

### Id: "aud-025" AUD-025 · ANM-121 to ANM-124

MINOR, results missing from the ledger. Class before: `UNDERCLAIMED`.

- **Evidence.** Four developments had no claim: compactness for infinitely many constraints, tag counts as chromatic numbers, a sharp stability radius, a sharp CHSH distance.
- **Consequence.** The paper was silent on its strongest quantitative results.
- **Repair.** Claims added with their terms.
- **Verification.** Types read, files compile.
- **Limitation.** None known.

### Id: "aud-026" AUD-026 · ANM-005, ANM-006

MAJOR, one result, two developments. Class before: `DUPLICATE`.

- **Evidence.** `Acquisition.lean` over bit vectors and `MonotoneAcquisition.lean` over `Finset` state the same theorems.
- **Consequence.** Two owners for one result.
- **Repair.** `CoreFinsetBridge.lean` carries every definition along an order isomorphism and derives both main theorems from the core (ANM-125).
- **Verification.** Compiles, standard axioms.
- **Limitation.** Four further pairs are matched by reading only. See Duplicates.

### Id: "aud-027" AUD-027 · lean4_anti_pattern_auditor.py

MINOR, checker with its own weaker parser.

- **Evidence.** It kept a line-based comment stripper beside the shared one, so nested comments and `/-` inside strings misled it.
- **Consequence.** Two tools could disagree about one file.
- **Repair.** It now imports the shared scanner.
- **Verification.** `test_sorry_after_nested_comment_is_reported`.
- **Limitation.** None known.

### Id: "aud-028" AUD-028 · ANM-007, ANM-087

MINOR, citations missing. Class before: `PARTIAL`.

- **Evidence.** Declarations that carry half of each sentence were not cited.
- **Consequence.** The ledger under-reported its own evidence.
- **Repair.** Citations added.
- **Verification.** All 474 cited names resolve in the compiled environment.
- **Limitation.** None known.

### Id: "aud-029" AUD-029 · anti_skill_catalog.v1.json

MINOR, stale generated file.

- **Evidence.** `test_the_committed_catalogue_is_current` already failed on the base revision.
- **Consequence.** The committed catalogue did not match its sources.
- **Repair.** Recompiled with its generator.
- **Verification.** 7 of 7 catalogue tests pass.
- **Limitation.** `capability_catalog_compiler --check` stops on a missing historical file, before and after this work.

### Id: "aud-030" AUD-030 · fm/lean/Aleph

MAJOR, outside this scope.

- **Evidence.** The default target names `AdmissionReplay` at a path where the file is not, and `7.0.GenesisGroundAndFibers.lean` uses names that do not exist.
- **Consequence.** Aleph does not build from its default target.
- **Repair.** None. Reported to its owner here.
- **Verification.** 50 other Aleph jobs built.
- **Limitation.** Open.

### Id: "aud-031" AUD-031 · ANM-047

MINOR, result exists elsewhere, not linked.

- **Evidence.** `GenesisComputation.Universal.reach_irreducible_not_computable` in `fm/lean/Aleph/SciencesTFQMPaper` shows, from Mathlib's halting theorem, that no computable function decides whether a fixed rule set reaches a word that cannot be rewritten, over a listed family of start words.
- **Consequence.** The paper called this open. A new proof campaign would have repeated it.
- **Repair.** Linked from the terms of ANM-047 and dropped from the new targets.
- **Verification.** Three source files compiled here with Mathlib v4.35.0, exit 0, standard axioms.
- **Limitation.** The version for arbitrary start words still has the term `Computable startWord`, which that file marks open.

### Id: "aud-032" AUD-032 · ANM-110

MINOR, wording disagrees with the paper. Class before: `PARTIAL`.

- **Evidence.** The sentence said that law and target fail at 0. For multiplication both hold at n = 0 and fail at n = 1, as the paper's table says and as the cited proofs use.
- **Consequence.** Ledger and paper gave different points.
- **Repair.** Sentence corrected.
- **Verification.** Read against the proofs of `mul_not_leftId` and `mul_target_refuted`.
- **Limitation.** None known.

## Lean

- **Builds from source.** `lake build` in `lean4`: exit 0, 60 jobs. `lake build` in `lean4/mathlib`: exit 0, 9072 jobs.
  Mathlib itself came from its own build cache.
- **Census of the compiled environment.** 4,143 declarations: 2,149 theorems, 1,862 definitions, 72 structures,
  60 inductive types. No `axiom` or `opaque` declaration, no `sorryAx`.
- **Axioms of the theorems.** 486 use none, 662 use only `propext` or `Quot.sound`, 1,001 use `Classical.choice`. No other axiom.
- **All 474 cited names** resolve. The table gives type, axioms and the project modules each one depends on.
- **Statement checks.** `StatementCensus.lean` flags six declarations, all described in AUD-001, AUD-006 and AUD-007. They stay as records.

The number of theorems is not a measure of progress. 51 of them were added by this audit.

## Coherence

How the parts relate, by strength of the relation.

| Relation | Parts |
| --- | --- |
| One result, proved so | Obstruction duality on bit vectors and on `Finset` (ANM-125 |
| One is a special case of the other | Upward closed goals inside convex goals inside all finite goals (ANM-005, 008, 056). Tags for conflicting pairs inside tags for conflict hypergraphs (ANM-050, 122). |
| Joined by a proved translation | Cost-bounded and plain reachability by lifting (ANM-013). Halting and rewriting (ANM-047). |
| Same statement, relation read by hand | The four pairs under Duplicates |
| Analogy only | Operads and antibodies with obstructions. The Symbol Game with report sufficiency. |
| Independent | Energy certificates (ANM-057), correlation tables (ANM-099, 124), false discovery (ANM-045 |

No two definitions were found to contradict each other. Section 7 of the [paper](../paper.md) lists what each step from a
failure to a repair rests on. Hitting every obstruction of an unprotected goal does not give a repair that keeps protected
states: `hitting_unprotected_obstructions_gives_no_protected_repair` refutes it. Target 031 asks for a condition under which
both are possible.

| Question of the request | What the corpus has | What is missing |
| --- | --- | --- |
| Is each failure certified? | Yes when any subset may be a witness (ANM-011, 014, 057 | A fixed witness language: 029 |
| Transport of obstructions | Quotients can erase them (ANM-063, 094). Lifts need reflection (ANM-018 | - |
| Does no obstruction give a repair? | For upward closed goals (ANM-005 | Protection: 031. Greedy steps: 041 |
| Can acquisition create obstructions? | For reachability none is new, but another can become minimal (AUD-005 | How often, for others: 030 |
| Repair that changes its own rules | Fixed finite facts only (ANM-023 | 032 |
| Beyond pairs | Acyclic covers (ANM-037, 093). Infinite families (ANM-121 | 033, 034 |
| Verified parts, verified whole | In an order (ANM-022, 067 | Loops: 035 |
| Change of representation | One proved isomorphism (ANM-125), orbits (ANM-101 | A general rule. None is claimed |
| Algorithms | Executable with correctness: 007, 013, 044, 046, 117. No complexity results | - |
| Learning | Weakest law from given verdicts (ANM-117 | From failures alone: 039 |

## Duplicates

| Relation | Pair |
| --- | --- |
| Proved | `Acquisition` and `MonotoneAcquisition`: main theorems of the second follow from the first |
| Equal types, replayed by Lean | `hits_of_validFamily` and `necessary_family_hits`; `mul_leftId_at_one` and `mulLeftIdAtOne`; two generated pairs |
| Same definition | `SignedClause` and `FinKnowledge`; `BitSet` and `Quadratization.Cube`; `LeftId` and `ZeroLeft` (twice |
| Same as a theorem in Aleph | `Recovered.Diagonal.fixed_point`; `Core.list_filter_nodup` |
| Not resolved | `GeneralGlobalization` with `AcyclicGlobalization`; `GeneralRepairAndGames` with `AdversarialRepair` and `ProtectedRepairCuts`; `ObstructionRealization` with `ObstructionHypergraphRealization`; `Acquisition` with `OptimalCounterexampleAcquisition` |

The core file is the owner in each case ([list](../lean4/README.md#owners-of-repeated-results)). Nothing was deleted: the Aleph
and core copies avoid an import, and the others have no bridge theorem yet.

## Code

- `code/` holds no program. The executable parts are Lean functions with correctness theorems.
- The scanner behind ANM-041 lost a `sorry` after a raw string (AUD-022). Repaired, 14 tests pass.
- `SymbolGame.lean` compiles alone, exit 0, no `sorryAx`. Apeiron's Rust check: 5 tests pass.
- Expected values in the new tests come from Lean's own verdict on each file, not from the code under test.

## AlephIR

| Question | Answer |
| --- | --- |
| Does it work? | 57 Python test modules. Six first failed because the compiled programs were missing; they pass after `cargo build --release` and `lake build aleph-export-ir aleph-demand-check aleph-blind-replay`. All Rust tests pass. |
| What it contributed | A second axiom census that agrees with Lean's. Four duplicate theorems and four duplicate definitions. Two equalities with Aleph theorems. |
| Verified by Lean | The four theorem pairs, by replay. `galois_iff`, `lfpFin_least` and `closeOp_closed_iff`, rebuilt from the export and matched. |
| Negative controls | Exchanging the two polars in `galois_iff`, and giving a theorem the proof of another: both rejected by the kernel. |
| Heuristic | 405 clusters of equal statement types, mostly definitions with a common type. Shape matches with Aleph such as `applyWord_append` and `evalWord_append`. |
| What it could not do | See that core and Mathlib versions are one result: more than 100 theorem pairs with one name, none reported. Search by goal. Replay proofs whose metadata the export erased: `mem_allSubsets`, `card_lt_of_ssubset`, `exists_min_key`, `lfpFin_is_fixed`. Finish `detect` on 6,992 records in 100 seconds. |
| What would have helped most | Comparison along a given isomorphism of types. Search for a more general theorem. Keeping proof metadata in the export. |

```bash
aleph-ir audit --out OUT --jsonl core.jsonl --jsonl ml.jsonl --whole-project     # 0 other axioms, 0 disagreements
aleph-ir audit --out OUT --jsonl thm.jsonl --verify-top 20 --lean-path PATH...   # 4 candidate pairs, 4 replayed
python3 -m unittest tests.test_phase10_blind_replay                              # 23 tests, exit 0
```

`mdata-erased` is a refusal, not a wrong answer, so no regression case was added.

## Skills and rules

| Change | Caused by |
| --- | --- |
| `AP_LN_005`: Lean file outside every build target, with a detector | AUD-023, AUD-024 |
| `AP_LN_006`: law stated between two proofs | AUD-006 |
| `AP_LN_007`: name ends in `_iff`, statement does not | AUD-001 |
| `AP_LN_008`: no Boolean function decides | AUD-007 |
| Shared comment scanner reads raw strings, and the Lean auditor uses it | AUD-022, AUD-027 |
| Anti-skill catalogue recompiled | AUD-029 |

Each check has a flagged and a benign case in `omega_engine/moscow/operads/tests/test_lean_statement_shapes.py`. The four
belong to the existing skill `techne-code-lean4-anti-patterns`. No rule file was added: a hidden hypothesis such as AUD-008 or a
sentence such as AUD-011 was found only by reading, and a rule that says "read carefully" changes no outcome. The rule gate
reports 79 findings before and after this work.

`auto-oe-autop` was run in its default form, the small finish step. Its nine-stage maintenance script is for explicit
maintenance requests and was not run.

## Gates

| Gate | Result | Basis |
| --- | --- | --- |
| A. Fidelity | Pass | 123 claims with a type, a class and an action in the table |
| B. Formal correctness | Pass, with six uncompiled fragments listed | Builds and census above |
| C. Consolidation | Pass, with four pairs unresolved | One bridge proved, nothing merged on similarity |
| D. Code | Pass for this scope | New regression tests; failures present on the base are listed below |
| E. Knowledge capture | Pass | Four checks with tests |
| F. Campaign | Pass | Fifteen prompts with certificates |
| G. Repository | See the pull request | |

## Open

State of 2026-12-30. For what has changed since, see [audit 002](audit_002.md).

| Type | Item |
| --- | --- |
| Missing mathematics | Targets 029 to 043. ANM-112, ANM-115, ANM-116 |
| Missing formalization | Four bridge theorems. Computability of the start word in Aleph (AUD-031 |
| Missing implementation | None that a claim relies on |
| Missing verification | Six fragments whose definitions are lost. The ten notes in `levels` |
| Missing external evidence | GAP-08: acceptance rates of real models |
| Failing before this work | Aleph's default target (AUD-030). `capability_catalog_compiler --check` stops on a missing file. `test_defect_2_sealed_records_immutability` and collection of `test_cull_candidates.py` fail on the base |
| Tools | No tool here compares an English sentence with a theorem |

The derivation graph `dag/derivation_dag.json` has no Anomalon nodes, so no status there changes. The links from the ledger to
the atlas were kept.

---

## Update 2027-01-01 (audit 003 pass)

This audit's text above is the record of 2026-12-30 and is not rewritten. State at the
[audit 003](audit_003.md) pin (`4c3c7a5193e103c7817c23dcd93c54cb422a3c5f`):

- The claim table [audit_001_correspondence.jsonl](audit_001_correspondence.jsonl) now covers all 207 claims
  (ANM-001 to ANM-209, less the two non-claims ANM-040 and ANM-042): the 123 records of this audit, with
  declaration line numbers updated to the pin (262 of 475 cited declarations had moved by 1 to 8 lines), plus
  84 records added by audit 003 for ANM-126 to ANM-209. Gap records now carry the claims that answered them.
- Counts in the "Lean" section above are superseded: at the audit 003 pin the core package builds with exit 0
  and the Mathlib package's build at the pin is reported in audit 003, Checks. The census at the pin is 114 Lean
  files, 6,259 declarations by text scan (3,925 theorems and lemmas); see audit 003 for the per-file table.
- AUD-030 (Aleph's default target) was closed by audit 002; it is still listed under "Open" above as of
  2026-12-30. The "Open" table is a record of that date.
- The ten notes in `levels/` that this audit did not cover were deleted from main on 2027-01-01
  (commit `10299db5b`), so the link to `../levels` in "Scope and revisions" no longer resolves in the
  tree; the notes remain in Git history at that commit's parent.
- Three cells of the Coherence table above lost their closing parenthesis when the table was written
  (the rows for ANM-125, for failure certificates and for transport). The sense is complete in each case;
  audit 003 lists them. They are left as written here, as part of the record.
