---
id: "DER-183"
code: "COMP-BOOLE-FROM-PRIMITIVE-DIFFERENCE"
title: "Boole from the Primitive Difference: Two-Slot Carrier as Bool, Shannon Expansion, NAND Completeness and the Reversible Embedding"
stage: "07_computation"
status: "DERIVED"
status_detail: "LEAN4_AND_PYTHON_VERIFIED"
placeholder: "C01"
lean_module: "Computation.BooleFromDifference"
lean_file: "lean4/Computation/BooleFromDifference.lean"
receipt: "dag/derivations/29_computation/evidence/lean_receipts/computation_boole_from_difference_verification.json"
parents:
  - "OWE-01"
  - "DER-01"
children:
  - "DER-185"
  - "OWE-60"
python_checks:
  - "scripts/check_primitive_difference.py"
  - "tests/test_boole_from_difference_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-183: Boole from the Primitive Difference: Two-Slot Carrier as Bool, Shannon Expansion, NAND Completeness and the Reversible Embedding

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

In lean4/Computation/BooleFromDifference.lean (new core-only derivation on the two-slot carrier of DER-01 for the route of atlas/ANA-670-MARK-TO-COMPUTATION/papers/from_first_mark_to_quantum_computing_frozen.md sections 1 and 5; no legacy Lean; layer formal distinction and structural obstruction, no physical reading): on any type with a fixed-point-free involution c and a point a such that every element is a or c a (admission two_slot_carrier), reading a as false gives maps toBool and ofBool that are mutually inverse (toBool_ofBool, ofBool_toBool) and send c to not (toBool_counterpart); without the two-slot hypothesis the transfer fails (toBool_counterpart_needs_two_slot), and the carrier of DER-01 is such a carrier (primitive_difference_two_slot). The Boolean laws hold by cases (boole_laws). Formulas in the difference of DER-01 and constants denote affine functions (xorForm_affine), conjunction is not affine (andFn_not_affine), so the difference alone does not express and (and_not_xor_expressible); formulas in and, or and constants are monotone (monoForm_monotone), so they do not express not (not_monotone_expressible). With an admitted NAND (admission admitted_conjunction): the multiplexer evaluates as stated (eval_mux), Shannon expansion f = (x and f1) or (not x and f0) holds (shannon_expansion), and every n-input Boolean function has a NAND formula of size at most budget n with budget 0 = 3 and budget (n+1) = 2 budget n + 7 (nand_complete), that is 10 2^n - 7 (budget_closed); the size bound is an upper bound for this construction, not a minimum. The map (x, y) to (x, y xor f x) is a self-inverse injection that reads f in its second slot (revEmbed_involutive, revEmbed_injective, revEmbed_reads_f). Helper statements: cons_zero, cons_succ, cons_eta (own vector cons, Fin.cons is not core), NandForm.eval_lift, NandForm.size_lift, ite_bool_select.

## §2. Lean Correspondence

Module `Computation.BooleFromDifference` in `lean4/Computation/BooleFromDifference.lean`, receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_boole_from_difference_verification.json`: 24 theorems, axiom tally Quot.sound, propext: 6; none: 8; propext: 10. No `Classical.choice`, no `sorry`, no Mathlib.

Main statements (DERIVED):

- `toBool_counterpart`
- `boole_laws`
- `and_not_xor_expressible`
- `not_monotone_expressible`
- `shannon_expansion`
- `nand_complete`
- `budget_closed`
- `revEmbed_involutive`

All 24 theorems of the receipt are bound to this node (surjective coverage).

## §3. Admissions, Neighbours and Labelled Claims

Admissions in the DAG: `S0_lean_core_host`.

Edges:

- from `OWE-01` (requires_admission): DER-183 names S0_lean_core_host, provided by OWE-01.
- from `DER-01` (derives): imports PrimitiveDifference and uses counterpart, counterpart_involution, counterpart_ne and difference on the two-slot carrier.
- to `DER-185` (extends_to, DERIVED): Shannon Circuit Counting: Fewer NAND Circuits Than Truth Tables Leaves a Function Uncomputed. NAND formulas of the Boole node are counted as straight-line circuits here; cited, not imported.
- to `OWE-60` (motivates_bridge, OWED or OPEN): Uniform quantum circuits and BQP as a conditional branch. the reversible embedding is a self-inverse bijection; unitarity is a further step.

## §4. Legacy Differences and Falsification Boundary

New derivation; no legacy Lean is reconstructed.

Falsification boundary: the receipt fails if a theorem is removed, renamed or gains an axiom; the statement mutations in `tests/test_boole_from_difference_mutations.py` must each fail to compile (run with `OMEGA_TEST_LEAN_MUTATIONS=1`). Nothing here is stated about P versus NP beyond the declared model, and no physical reading is claimed.
