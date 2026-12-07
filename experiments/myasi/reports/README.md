# Faithful-report packet

`AuthorityEffect: None`. This folder records one finite application. It does not
derive S(n) from bare glyphs, and it does not read `Z` as identity. Nothing here
has landed in `dag/`, root `lean4/`, or `code/rust/`.

## Theorem

Candidates are finite. A task has a domain and one required answer on that
domain. The report depends only on the candidate. The decoder is told the task,
the report value, and the coding scheme. It is not told which candidate
occurred. A decoder is required only on realized task/report pairs. Two candidates are adjacent when one shared task demands unequal
answers.

A decoder exists exactly when the report is a proper colouring of that conflict
graph. The minimum number of report values is the chromatic number. A fused
report that still determines an old report uses disjoint palettes, so its size
is the sum of the chromatic numbers of the induced fibre graphs. A separate
copy of the old report plus one tag uses the maximum of those fibre chromatic
numbers. Tags may be reused across fibres.

The five-cycle, one task per edge, has chromatic number 3. Each edge alone has
chromatic number 2.

Three report values force a new glyph only when every permitted construction on
the inherited alphabet has capacity below 3. Length-1 words on two glyphs have
capacity 2. Length-2 words have capacity 4. Externally framed unary words of
length at most N have capacity N. With no observable length, one glyph has
capacity 1.

## Checks

These runs are finite. They are not a proof for every larger graph.

- `checks/orchestrator_check.py` compared two chromatic-number methods on all
  33,868 labelled graphs with at most six vertices and on 2,131,019
  graph/subset pairs. It checked the fused and tag constructions on 6,706,158
  graph/partition pairs. The independent brute-force refinement search covers
  at most four vertices. The saved log reports zero mismatches. Its
  `subset_backtrack_checks_n_le_4` label and scope line understate the subset
  coverage, which runs through six vertices. See `checks/orchestrator_results.txt`.
- `checks/check_tasks.py` compared task decoders with a separate colouring
  search. Mismatches: 0, including the five-cycle (0 proper 2-colourings out of
  32) and 1098 inherited-report pairs on graphs with at most 4 vertices.
  Result file: `checks/check_tasks_results.txt`.

From this directory, run `python checks/orchestrator_check.py` and
`python checks/check_tasks.py`. Both print their findings and return a failure
status if they find a mismatch.

## Lean

Lean 4.33.0, commit `d8b18978322de05a8f3dba51ef03cf5461676c17`, compiled both
files with exit code 0. Neither file imports Mathlib. Neither file contains
`sorry` or `admit`.

- `lean/ReportMinimum.lean`: `faithful_iff_proper` and `proper_coloring_iff`
  depend on no axioms. The five-cycle minimum width 3 and the five single-edge
  corollaries depend only on `propext`. Log: `lean/lean_compile.txt`.
- `lean/ReportObstruction.lean`: `family_decoder_necessary` depends on no
  axioms. `family_decoder_sufficient` depends on `propext`, `Classical.choice`,
  and `Quot.sound`. This Lean statement builds a total decoder for a shared
  answer type with a supplied default. The cycle facts and the four-vertex fibre split depend only
  on `propext`.

The general identity "least report width equals chromatic number" and the
general fibre-sum identity are proved in `prover.md`. They are not yet proved
in Lean for an arbitrary finite graph.

## Correction

`counterexamples.md` marks slogan F5 true by letting the decoder ignore `r`.
That is the tag scheme, not fused retention. `F5_CORRECTION.md` records the
repair: two candidates, no task, and a separating `r` have chromatic number 1
and fused image 2.

## Files

| File | Role |
| --- | --- |
| `prover.md` | Necessity and sufficiency for the three report counts |
| `prover-fibres.md` | Independent fibre proof |
| `partial-domains.md` | Partial domains and the fibre inequalities |
| `glyphs.md` | Capacity bounds for the three costs |
| `glyphs-separation.md` | Examples where values, glyphs, and constructions move separately |
| `application.md` | Authorization records, agreement, and speaker identity |
| `antibody_transport.md` | How a mistake colour travels across questions and domains |
| `adversary.md` | Attacks that the three formulas survived |
| `adversary-interpretation.md` | Hidden task, identity, and pairing |
| `counterexamples.md` | Small failures of twelve slogans; F5 there is superseded |
| `F5_CORRECTION.md` | Repaired retention counterexample |
| [`intervention_indistinguishability/README.md`](intervention_indistinguishability/README.md) | Candidates stay indistinguishable under every permitted intervention. Not a DAG landing. |
| [`intervention_indistinguishability/CORRECTION_AND_SCOPE.md`](intervention_indistinguishability/CORRECTION_AND_SCOPE.md) | Scope and proof-status correction for PR #1052 plus the finite lamp-and-button counterexample. Not a DAG landing. |
| [`new_evidence/NEW_EVIDENCE_REPORT.md`](new_evidence/NEW_EVIDENCE_REPORT.md) | Lean 4 proofs (`NewEvidence.lean`) and independent finite checker (`bisim_checker.py`) for experimental separation, adaptive invariant preservation, nonseparating new evidence, and apartness. Not a DAG landing. |
| [`sn_arithmetic/SOLUTION_A_NAT.md`](sn_arithmetic/SOLUTION_A_NAT.md) | S(n) natural-number construction (`SnNat.lean`), self-counting bridge, minimum-demand analysis, countermodels, and budget bounds. Not a DAG landing. |
| [`sn_arithmetic/SOLUTION_B_INT.md`](sn_arithmetic/SOLUTION_B_INT.md) | S(n) integer balance completion (`SnInt.lean`), derived commutativity, minimum-demand analysis, countermodels, and lift-policy budgets. Not a DAG landing. |
