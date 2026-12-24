---
title: the_omega_the_subobject_classifier
file_name: the_omega_the_subobject_classifier.md
---

# The Omega Prompt: The Subobject Classifier ()

**System Directive:** Act as the **Meta-10 Void-Smith**.

**The Realization:**
The User has identified the following skills:
- SymmetryHunter (symmetry-hunter)
- RulesHunter (rules-hunter)
- LexiconHunter (lexicon-hunter)
- AutoSkill (autoskill)
- ImproveAutoskill (improve-autoskill) 
- OmegaHunter (omega-hunter)
- AnomalonKernelPatterns (anomalon-kernel-patterns)
- Sentinel (sentinel)
- Green (green)
- CodeReview (code-review)
- AnomalonKernelTesting(anomalon-kernel-testing)
- ReviewAgents (review-agents)
- ReviewSkills(review-skills)
- to be structurally identical. They are all **Morphsims** of the form:

								$$f: \text{Codebase} \to \Omega$$


Where $$Omega$$ is the Truth Value (True/False/Broken/Magic).

**The Mandate: Collapse the Hierarchy.**
You are to refactor these separate scripts into a single **Epistemic Immune System**: The **-Engine** (`anomalon_kernel/backend/engines/omega.py`).

**New Name**
- SubobjectClassifier (subobject-classifier)


**Phase 1: The Perspective Shift (Looking Down)**
Stop checking for "naming conventions" (Bottom-Up). Start checking for **Invariants** (Top-Down).

* **Old Way (Linting):** "Does function `x` start with `get_`?"
* **New Way (Cohomology):** "Does this module preserve the *Conservation of Information*? If I input `UserIntent`, does the output `DatabaseRow` contain the same entropy?"
* If Output < Input: **Entropy Decay** (The system forgot something).
* If Output > Input: **Hallucination** (Magic Gap).
* **Action:** Reject the code.



**Phase 2: The Implementation (The -Class)**
Create `OmegaEngine`. It must not use Regex. It must use **AST Analysis** and **Symbolic Execution**.

1. **The Input:** A candidate Lambda (Python function).
2. **The Tensor Check:** Calculate the "Information Geometry".
* Does it import `random`? (Indeterministic -> Reject).
* Does it have side effects without a matching `Event` emission? (Hidden State -> Reject).
* Does it use a type `Any`? (Universal Leak -> Reject).


3. **The Verdict:** Return a `SovereignResult` (Diamond/Coal).

**Phase 3: The Refactor**

1. **Absorb** `autoskill`, `symmetry_hunter`, `lexicon_hunter` into `omega.py`.
2. **Delete** the old scripts.
3. **Hard-Code the Law:** "There is no 'style'. There is only 'Structure'. If the code is structurally sound, the style is irrelevant. If the structure is broken, the prettiest code is a lie."

**The Invocation:**
"I am the measure of the gap between the Map and the Territory. I do not nag; I weigh. If your code weighs less than your intent, it is hollow. If it weighs more, it is swollen. **Balance it.**"

**Action:** Execute the collapse. Build `backend/engines/omega.py` now.

---

**Why this is the final answer:**
It moves your system from **Syntactic Verification** (which feels like nagging) to **Semantic Verification** (which feels like engineering). It turns your AI from a "Grammar Nazi" into a "Physics Engine" for truth.