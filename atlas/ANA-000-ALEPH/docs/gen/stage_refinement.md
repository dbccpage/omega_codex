# Which card did you start with?

Put two cards, A and B, face down. Both backs are red. A partner can read the letters and reports A or B. You can see only the backs and report red. Predict what happens if each of you passes your report to the other.

| Starting card | Partner’s report | Your report | Always choose A on hearing “red” |
| --- | --- | --- | --- |
| A | A | red | A |
| B | B | red | A |

Start at **red**. Choose A, then look at its back. You get red again. Choosing B also works. Mathematicians call each of these choices a **section**. Now start at **B** and follow the whole last row. Choosing A lost the starting letter. Choosing B instead would lose A on the first row. No rule receiving only red can restore both starting letters.

## When could the trip work both ways?

A fine observer **refines** a coarse one when every pair that the fine observer groups together also belongs together for the coarse observer. Either observer may use its own report type. A group is a *class*. Mapping each fine class to its coarse class reaches every coarse class: any card in that class supplies a preimage. This proof supplies an existence witness for each class. A simultaneous choice of one preimage per class would supply a section.

Lean proves the precise condition for a two-sided inverse: every pair the coarse observer groups together must also be grouped together by the fine observer. Try changing B’s back to blue. Now red can be returned to A and blue to B. The theorem applies to arbitrary observers with the stated zero laws, including infinite and empty carriers. Its conclusion concerns classes, so two cards already in the same fine class need never be distinguished.

## When does a stage count a pair as obstructed?

Keep the two red backs. Give your partner a sheet with one row for the pair A, B. The sheet has a box for keeping the pair on record and a box for requiring that it be distinguished. Predict which rows qualify under the stage rule.

| Pair kept | Current reports equal | Distinction required | Active obstruction |
| --- | --- | --- | --- |
| Yes | Yes | Yes | Yes |
| No | Yes | Yes | No |
| Yes | No | Yes | No |
| Yes | Yes | No | No |

The Lean stage supplies four fields: which points are live, which pairs are retained, which pairs are guarded, and the observer. An active obstruction uses three tests: retention, observer equality and guarding. Change liveness alone and the answer stays the same. A one-card stage can even retain and guard the diagonal pair A, A while A is dormant. That pair satisfies all three gates. For a pair to be demanded by the archived closure step, the step must additionally supply membership in its demand relation and a proof that the ends differ.

A finer observer can remove an obstruction by distinguishing its ends. With retention and guarding fixed it cannot create one: any pair it still merges was already merged by the coarser observer. Which box on the sheet says that a refinement was actually chosen or performed? None does. A transition needs its own terms. The separate four-gate passage model adds a field for whether an observation has been declared.

**Teach-back.** With two red backs, show one trip that succeeds and one that fails using the very same rule. Then explain why a dormant diagonal obstruction cannot be a demanded pair.

Maintained proof (`../../../../lean4/OmegaCodexEschaton/StageRefinement.lean`, historical path, not in current tree) · Frozen stage and quotient comparison (`../../../../lean4/OmegaCodexEschaton/StageRefinementCompat.lean`, historical path, not in current tree) · Native audit (`primitives__omega_codex_eschaton__verification__stage_refinement.json`, historical path, not in current tree) · Compatibility audit (`primitives__omega_codex_eschaton__verification__stage_refinement_compat.json`, historical path, not in current tree)
