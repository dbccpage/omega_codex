# Indistinguishability check (repaired active note)

This file records a finite illustration and a textual document-structure check. It is **not** the mathematical proof.

- **Mathematical proof:** fixed-evidence postprocessing invariance (`E(x) = E(y) -> p(E(x)) = p(E(y))`), stated in prose in `proposer.md` and proved in Lean 4 in [`../new_evidence/NewEvidence.lean`](../new_evidence/NewEvidence.lean).
- **Review record:** `decider.md` and `swarm-record.md` record a review of the proposer argument against the opposer attack. They are preserved unchanged as frozen historical transcripts and are not the proof.
- **Finite illustration and document-structure check:** `check_observations.py` recomputes the finite pair witness, executes the finite lamp-and-button experimental counterexample, and checks that expected headings exist in order in the frozen transcripts. That check is textual, not a semantic proof checker.

## 1. Fixed-evidence postprocessing invariance (finite illustration)

`L` and `R` are distinct candidates (`L != R`) sharing admitted evidence `E(L) = E(R) = "authorize"`.

Under the fixed-evidence restriction (Definition 3 of `proposer.md`), every permitted observation factors through `E`:

- **Class R** (`e |-> e`) is the identity special case of Class P.
- **Class P** (`e |-> p(e)`) is any function of `E` alone.
- **Class Q** (for each fixed outside task index `q`, `e |-> g_q(e)`) is also a special case of Class P.

Consequently `p(E(L)) = p(E(R))` for every such map. Asking for the candidate's own name returns `"L"` vs `"R"`, which does not factor through `E` and is therefore excluded by Definition 3. Excluding it by definition illustrates the boundary of fixed-evidence postprocessing; it does not resolve what happens when an actor performs an experiment that acquires new evidence.

## 2. Finite experimental device counterexample (lamp and button)

To separate **action selection** (`a = policy(E(c))`) from **experimental response** (`O(c, a)`), `check_observations.py` runs a 4-state finite lamp box `(wired, paint) in {True, False} x {matte, gloss}`:

- Every configuration has the same initial report `E(c) = "unpressed_lamp_box"`.
- The evidence-dependent policy selects the same action `a = "press_button"` on every configuration.
- The experimental response returns `"lamp_lit"` when `wired = True` and `"lamp_dark"` when `wired = False`.
- The retained report `(E(c), O(c, press_button))` recovers the target `wired`, while distinct configurations `W0 = (True, matte)` and `W1 = (True, gloss)` keep the same retained report `("unpressed_lamp_box", "lamp_lit")` so full candidate identity remains unresolved.

## 3. Document-structure check and regressions

`check_observations.py` verifies exact heading presence and order in `proposer.md`:

1. `## Definitions`
2. `### 1. Candidate`
3. `### 2. Total admitted evidence`
4. `### 3. Permitted intervention`
5. `### 4. Resulting observation`
6. `## Premise`
7. `## Inference`

Missing headings fail explicitly rather than returning `-1 < pos("## Inference")`. See `test_check_observations.py` for the regression suite and `indistinguishability-run.txt` for the latest captured JSON output.
