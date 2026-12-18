# PR #1513 final integration repair receipt
Head glm/experiments-003-005-aleph-recovery @ 770d8510 (prior repair), base main e47dfa4f.
Runner: run_controls.sh references AdversarialControls.lean only, fail-closed
(pinned Lean 4.33.0 verified, forbidden sorry/admit/native_decide/axiom scan,
compilation + exhaustive axiom audit of all 50 theorems + Python; any failure
nonzero). Executed committed runner: exit 0. Negative controls: wrong toolchain
(4.35.0) exit 1; injected sorry exit 1.
tracesUpTo2 includes empty trace (13 traces, length <=2 over {0,1,2}).
controls.py joint codomain expression simplified.
Standalone AdversarialControls.lean/controls.py are independent reference
models, labelled as such; they do NOT exercise canonical Aleph implementations.
AlephOwnerControls.lean: import-based controls exercising canonical owners
(FiberDescent obstructionIn/factors_of_fiberConstant/joint refinement,
TaskBoundReplay replay receipt + checked budget refusal), no shadow definitions.
Compiled exit 0 against local fm/lean Aleph mirror oleans (LEAN_PATH), pinned
4.33.0; axioms subset {propext, Quot.sound, Classical.choice}, no sorryAx.
Repository-integrated build: no lakefile registers these modules (no root
lakefile); fm/lean aggregate build not run in this pass — owner controls
verified against mirror closure only, exact-tree CI owed. PR compile receipts
for 003/004/005 modules remain supplied, not recomputed.
Ownership: Bij/DiffObs/PresIso canonical Aleph FamilyClosureNaturality, Pres
PresentationIdentity, transport PresentationTransport; local compatibility
definitions retained with explicit fences, delete-and-import owed (no shims).
Extractor: none in Aleph (obstructionIn Bool checker only); extraction open.
CEC-17 UNSUPPORTED/OUT_OF_SCOPE. AuthorityEffect: None.
