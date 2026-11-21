---
id: "DER-185"
code: "COMP-SHANNON-CIRCUIT-COUNTING"
title: "Shannon Circuit Counting: Fewer NAND Circuits Than Truth Tables Leaves a Function Uncomputed"
stage: "07_computation"
status: "DERIVED"
status_detail: "LEAN4_AND_PYTHON_VERIFIED"
placeholder: "C03"
lean_module: "Computation.CircuitCounting"
lean_file: "lean4/Computation/CircuitCounting.lean"
receipt: "dag/derivations/29_computation/evidence/lean_receipts/computation_circuit_counting_verification.json"
parents:
  - "OWE-01"
  - "DER-183"
children:
  - "OWE-59"
python_checks:
  - "scripts/check_primitive_difference.py"
  - "tests/test_circuit_counting_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-185: Shannon Circuit Counting: Fewer NAND Circuits Than Truth Tables Leaves a Function Uncomputed

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

In lean4/Computation/CircuitCounting.lean (core-only new derivation of the counting argument of Shannon 1949, Bell System Technical Journal 28; no legacy Lean, no file of TFQM@fdf9bbd6e793378f2fb11b0fc715c0a7fa3e1b4d is reconstructed, the atlas from_first_mark_to_quantum_computing.md mentions circuits only in section 5; layer structural obstruction, no physical reading): a NAND straight-line circuit on n inputs with s gates is a gate list and a declared output wire, gate i reading two wires below n + i and writing wire n + i with not (w a and w b), output a wire below n + s (WF, evalL, eval on Fin n -> Bool as in the Boole slice); there are no constant wires, so at n = 0 no circuit is well formed (no_wf_zero) and the n = 0 case is vacuous, the claims are meant for n >= 1; gates are ordered pairs with a = b allowed, so the count is exact for this model and over-counts NAND-equivalent circuits by about 2^s, which only weakens the bound; the explicit list circuits n s contains exactly the well-formed circuits (mem_circuits) and has length circuitCount n s = (prod over i < s of (n+i)^2) * (n+s) (length_circuits, gateCount), bounded by (n+s)^(2s+1) (gateCount_le, circuitCount_le); truth tables are the Bool lists of length 2^n, listed by tables n with length 2^(2^n) and no duplicates (length_tables, nodup_bitLists, mem_bitLists); a circuit with at most s gates pads to one with exactly s gates and the same truth table (pad_to_exact, pad_preserves_eval). Main statement: if circuitCount n s < 2^(2^n), some truth table of length 2^n is the table of no circuit with at most s gates (shannon_counting), by a choice-free pigeonhole (nodup_length_le_of_subset); the same under the explicit bound (n+s)^(2s+1) < 2^(2^n) (shannon_counting_bound) and with a function (Fin n -> Bool) -> Bool that differs on some input from every such circuit (shannon_counting_fn, via map_lookupD). Task compute a given n-input Boolean function on every input, comparison class NAND straight-line circuits with at most s gates, cost gate count. Decided instances: circuitCount 4 2 = 2400 < 65536 and 6^5 < 65536, so some 4-input function needs at least 3 gates (count_4_2, bound_4_2, four_input_needs_three), the count fails at n = 4, s = 3 (count_4_3); at n = 5 the exact count 2286144000 < 2^32 reaches s = 5 while the bound reaches only s = 4 (count_5_5, five_input_needs_six); over the whole enumeration of 12 one-gate circuits on 2 inputs none computes xor (xor_no_one_gate). Countermodel for the counting hypothesis: at n = 1, s = 3 there are 144 circuits and every one of the 4 tables is computed (all_one_input_tables_computed), so the conclusion of shannon_counting fails there (counting_conclusion_fails_1_3). The asymptotic 2^n/n form (Shannon 1949) and the matching upper bound (Lupanov 1958) are imported, not derived.

## §2. Lean Correspondence

Module `Computation.CircuitCounting` in `lean4/Computation/CircuitCounting.lean`, receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_circuit_counting_verification.json`: 44 theorems, axiom tally Quot.sound, propext: 28; none: 5; propext: 11. No `Classical.choice`, no `sorry`, no Mathlib.

Main statements (DERIVED):

- `shannon_counting`
- `shannon_counting_bound`
- `shannon_counting_fn`
- `pad_to_exact`
- `mem_circuits`
- `length_circuits`
- `circuitCount_le`
- `nodup_bitLists`
- `nodup_length_le_of_subset`
- `four_input_needs_three`
- `five_input_needs_six`
- `xor_no_one_gate`
- `all_one_input_tables_computed`
- `counting_conclusion_fails_1_3`
- `no_wf_zero`

All 44 theorems of the receipt are bound to this node (surjective coverage).

## §3. Admissions, Neighbours and Labelled Claims

Admissions in the DAG: `S0_lean_core_host`.

Named modelling inputs (hypotheses or declared carriers, not Lean axioms):

- nand_straight_line_model
- truth_table_order

Edges:

- from `OWE-01` (requires_admission): DER-185 names S0_lean_core_host, provided by OWE-01.
- from `DER-183` (extends_to): NAND formulas of the Boole node are counted as straight-line circuits here; cited, not imported.
- to `OWE-59` (motivates_bridge, OWED or OPEN): Shannon entropy and the coding theorems need a real-number host. the circuit-counting obstruction is the counting form of the Shannon bound.

## §4. Legacy Differences and Falsification Boundary

No legacy Lean exists for this slice. Relative to the plan row: the circuit carries a declared output wire (so padding to exactly s gates preserves the table), hence the count is (prod (n+i)^2)(n+s) and the bound is (n+s)^(2s+1), not (n+s)^(2s); the pigeonhole is a local lemma because core List.Nodup.length_le_of_subset depends on Classical.choice; the asymptotic 2^n/n form and Lupanov's upper bound are imported, not stated.

Falsification boundary: the receipt fails if a theorem is removed, renamed or gains an axiom; the statement mutations in `tests/test_circuit_counting_mutations.py` must each fail to compile (run with `OMEGA_TEST_LEAN_MUTATIONS=1`). Nothing here is stated about P versus NP beyond the declared model, and no physical reading is claimed.
