---
id: "DER-182"
code: "COMP-WORD-REWRITING-BASE"
title: "Word Rewriting over Admitted Marks: One Step, Reach, Contexts"
stage: "07_computation"
status: "DERIVED"
status_detail: "LEAN4_AND_PYTHON_VERIFIED"
placeholder: "C00"
lean_module: "Computation.Rewriting"
lean_file: "lean4/Computation/Rewriting.lean"
receipt: "dag/derivations/29_computation/evidence/lean_receipts/computation_rewriting_verification.json"
parents:
  - "OWE-01"
children:
  - "DER-186"
  - "DER-187"
  - "DER-188"
  - "DER-191"
python_checks:
  - "scripts/check_primitive_difference.py"
  - "tests/test_rewriting_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-182: Word Rewriting over Admitted Marks: One Step, Reach, Contexts

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

In lean4/Computation/Rewriting.lean (core-only restatement of the rewriting relation of TFQM@fdf9bbd6e793378f2fb11b0fc715c0a7fa3e1b4d:fm/lean/Studies/GenesisComputation.lean, Step, Reach and inRules; layer operational specification, no physical reading): for a declared rule relation R on words over a mark type, one step replaces an occurrence of a left side l by its right side r inside u ++ l ++ v (Step), Reach is its reflexive transitive closure grown at the end, inRules reads a finite rule list as a relation and Irreducible means no step applies. Carried: one step is a reach (Reach.single), reaches compose (Reach.trans), a step can be put in front of a reach (Reach.head), and steps and reaches are preserved under putting the words into a context (Step.context, Reach.context). The shared base of the computation slices; the legacy definitions are kept, with Mathlib's ReflTransGen replaced by an own inductive. Admission: the declared rule relation, an input of every statement.

## §2. Lean Correspondence

Module `Computation.Rewriting` in `lean4/Computation/Rewriting.lean`, receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_rewriting_verification.json`: 5 theorems, axiom tally none: 3; propext: 2. No `Classical.choice`, no `sorry`, no Mathlib.

Main statements (DERIVED):

- `Reach.single`
- `Reach.trans`
- `Reach.head`
- `Step.context`
- `Reach.context`

All 5 theorems of the receipt are bound to this node (surjective coverage).

## §3. Admissions, Neighbours and Labelled Claims

Admissions in the DAG: `S0_lean_core_host`.

Edges:

- from `OWE-01` (requires_admission): DER-182 names S0_lean_core_host, provided by OWE-01.
- to `DER-186` (derives, DERIVED): Words and Rewriting over Admitted Marks: Separated Alphabets, Renaming, One-Hole Contexts, Decided Bounded Reach with a Sound Verdict, and Supply Growth. imports Computation.Rewriting and uses Step, Reach and Irreducible.
- to `DER-187` (derives, DERIVED): Turing Machines by Word Rewriting: TM0 Step Simulation Both Ways, Halting as Irreducible Reach, Finite Rule List and the Right-Runner. imports Computation.Rewriting and uses Step, Reach and Irreducible.
- to `DER-188` (derives, DERIVED): Diagonal Halting Obstruction for Declared Program Systems, Class-Relative Transport, and the Normal-Form Reach Bridge. imports Computation.Rewriting and uses Step, Reach and Irreducible.
- to `DER-191` (derives, DERIVED): Polynomial Budgets, P and NP over a Declared Cost Model, Choice Replay for an Abstract Step System and Step-Bounded Rewriting Certificates. imports Computation.Rewriting and uses Step, Reach and Irreducible.

## §4. Legacy Differences and Falsification Boundary

New derivation; no legacy Lean is reconstructed.

Falsification boundary: the receipt fails if a theorem is removed, renamed or gains an axiom; the statement mutations in `tests/test_rewriting_mutations.py` must each fail to compile (run with `OMEGA_TEST_LEAN_MUTATIONS=1`). Nothing here is stated about P versus NP beyond the declared model, and no physical reading is claimed.
