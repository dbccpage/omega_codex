# Correction and scope note for PR #1052 (`intervention_indistinguishability`)

`AuthorityEffect: None`. This successor note records the repairs applied on top of commit `da3d2d3901bc25f86a1029b603a43f904f95c006` (`origin/myasi/intervention-indistinguishability`).

## Frozen historical transcripts preserved

The four attributed Grok role records are preserved unchanged as historical transcripts:

- `proposer.md`
- `opposer.md`
- `decider.md`
- `swarm-record.md`

They are not rewritten to look as though they originally carried the repaired wording or scope. The active notes (`README.md`, `indistinguishability-check.md`), the checker (`check_observations.py`), and the regression tests (`test_check_observations.py`) carry the corrections below.

## What changed and why

### 1. Document-structure checker false positive repaired

In `da3d2d3901bc25f86a1029b603a43f904f95c006`, `check_observations.py` checked:

```python
PROPOSER.find("### 1. Candidate") < PROPOSER.find("## Inference")
and PROPOSER.find("### 3. Permitted intervention") < PROPOSER.find("## Inference")
and PROPOSER.find("### 4. Resulting observation") < PROPOSER.find("## Inference")
```

Because `str.find()` returns `-1` when a heading is missing, deleting the entire `## Definitions` section made `-1 < pos("## Inference")` evaluate to `True` and passed all seven role checks. The check also omitted `### 2. Total admitted evidence`, `## Definitions`, and `## Premise`.

**Repair:**
- `check_proposer_document_structure` now locates exact markdown heading lines for all seven expected headings (`## Definitions`, `### 1. Candidate`, `### 2. Total admitted evidence`, `### 3. Permitted intervention`, `### 4. Resulting observation`, `## Premise`, `## Inference`), rejects any missing heading with a clear diagnostic, and verifies their strict sequential order before `## Inference`.
- `check_document_structure` checks `## Best attempt` exists in `opposer.md` before splitting.
- The check is explicitly labeled as a **document-structure check** (`semantic_proof_checker: false`), not a semantic proof checker.
- Focused regression tests in `test_check_observations.py` verify that the current valid document passes, deleting any single heading fails, deleting the entire `## Definitions` section fails, moving any definition after `## Inference` fails, and swapping definition order fails.

### 2. Proof-status language separated

Earlier drafts in `check_observations.py` and `indistinguishability-check.md` stated *"the proof is the decider's judgment"* / *"The proof is the decider conclusion in swarm-record.md"*.

Those three roles are now kept strictly separate in every active file and receipt:

- **Mathematical proof:** the formal argument itself — in prose (`proposer.md`, bounded to fixed-evidence postprocessing) and in Lean 4 (`../new_evidence/NewEvidence.lean`).
- **Decider review:** `decider.md` and `swarm-record.md` supply an agent review of the proposer argument against the opposer attack. Agreement among agents is a review result, not a mathematical proof.
- **Python script (`check_observations.py`):** supplies a finite illustration and a textual document-structure check, not a general proof or semantic verifier.

### 3. Fixed-evidence postprocessing invariance preserved under an accurate scope

The proposer's mathematical argument correctly establishes **fixed-evidence postprocessing invariance**:

> If `E(x) = E(y)`, then every function `p` of `E` alone satisfies `p(E(x)) = p(E(y))`.

Within that fixed-evidence scope:
- **Class R** (re-presenting `E`) is the special case `p = id` of Class P.
- Every **fixed instance of Class Q** (a fixed outside task index `q` answered by `g_q(E(c))`) is the special case `p(e) = g_q(e)` of Class P.

What that restriction does **not** settle is the substantive question about acquiring new evidence through experiments or instruments. Defining "permitted intervention" to mean "observation is already a function of `E`" excludes experimental interaction by definition rather than deriving an experimental limitation.

### 4. New finite experimental counterexample (button-and-lamp device)

To make the action-selection vs. experimental-response split concrete without relying on a hidden-name oracle, `check_observations.py` now includes a 4-configuration lamp-and-button device `(wired, paint) ∈ {True, False} × {matte, gloss}`:

- **Initial evidence:** identical across all four configurations (`"unpressed_lamp_box"`).
- **Evidence-dependent action:** `policy(E)` selects the same action (`"press_button"`) on all four configurations.
- **Experimental response:** `O(c, "press_button")` returns `"lamp_lit"` when `wired = True` and `"lamp_dark"` when `wired = False`.
- **Task recovery vs. residual ambiguity:** the retained report `(E(c), O(c, press_button))` recovers the target `wired`, while `(True, matte)` and `(True, gloss)` remain distinct configurations with identical retained reports.

The Lean 4 formalization of this device, along with the general evidence-refinement, adaptive invariance, nonseparating-new-evidence, and apartness theorems, is in [`../new_evidence/NewEvidence.lean`](../new_evidence/NewEvidence.lean) and explained in [`../new_evidence/NEW_EVIDENCE_REPORT.md`](../new_evidence/NEW_EVIDENCE_REPORT.md).
