# Intervention indistinguishability (repaired active summary)

`AuthorityEffect: None`. This folder preserves the original PR #1052 (`da3d2d3901bc25f86a1029b603a43f904f95c006`) transcripts together with the repaired checker, regression tests, and scope corrections. Nothing here lands in `dag/`, root `lean4/`, or `code/rust/`.

## Proof-status separation

Keep three statuses separate across all files in this folder:

1. **Mathematical proof:** the formal argument itself — **fixed-evidence postprocessing invariance**: if `E(x) = E(y)`, then every function `p` of `E` alone satisfies `p(E(x)) = p(E(y))`. See the Lean 4 formalization in [`../new_evidence/NewEvidence.lean`](../new_evidence/NewEvidence.lean).
2. **Review artifact:** `decider.md` and `swarm-record.md` record an agent review of `proposer.md` against `opposer.md`. A decider's judgment is a review, not a mathematical proof.
3. **Finite illustration and document-structure check:** `check_observations.py` recomputes finite examples and verifies heading presence/order in the frozen markdown transcripts. It is not a semantic proof checker and not a general proof.

## Preserved fixed-evidence theorem and its boundary

The proposer argument establishes **fixed-evidence postprocessing invariance**:

- Given `E(x) = E(y)`, any function `p` of `E` alone satisfies `p(E(x)) = p(E(y))`.
- Class R (re-presenting `E`) is the special case `p = id` of Class P.
- Each fixed instance of Class Q (a fixed task index `q` answered by `g_q(E(c))`) is the special case `p(e) = g_q(e)` of Class P.
- Indistinguishability under `E` (`E(x) = E(y)`) does not identify `x` with `y`.

This fixed-evidence restriction does **not** answer what happens when an actor interacts with the system to obtain new evidence. Restricting "permitted" to observations already determined by `E` rules out genuine experiments by definition. For the substantive new-evidence development (separating action selection `a = policy(E(c))` from experimental response `O(c, a)`, adaptive invariant preservation, nonseparating new evidence, and the connection to `fm/lean/Apartness.lean`), see [`../new_evidence/NEW_EVIDENCE_REPORT.md`](../new_evidence/NEW_EVIDENCE_REPORT.md).

## Run and tests

From the repository root:

```text
python experiments/myasi/reports/intervention_indistinguishability/check_observations.py
python -m unittest discover -s experiments/myasi/reports/intervention_indistinguishability -p "test_*.py" -v
```

## Files

| File | Role |
| --- | --- |
| `CORRECTION_AND_SCOPE.md` | What changed after `da3d2d3901bc25f86a1029b603a43f904f95c006` and why |
| `check_observations.py` | Repaired document-structure check, fixed-evidence illustration, and finite lamp-and-button experimental counterexample |
| `test_check_observations.py` | Focused regression tests for missing/reordered headings and payload checks |
| `indistinguishability-check.md` | Active check note separating proof, review, and finite illustration |
| `indistinguishability-run.txt` | Captured JSON output of `check_observations.py` |
| `proposer.md` | Frozen historical attributed proposer transcript |
| `opposer.md` | Frozen historical attributed opposer transcript |
| `decider.md` | Frozen historical attributed decider review transcript |
| `swarm-record.md` | Frozen historical combined transcript |
