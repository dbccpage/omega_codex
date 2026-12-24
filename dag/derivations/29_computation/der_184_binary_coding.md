---
id: "DER-184"
code: "COMP-BINARY-CODING-EXACT-WIDTH"
title: "Binary Coding of Marks: Injective Word Codes and the Exact Fixed Width N <= 2^w"
stage: "07_computation"
status: "DERIVED"
status_detail: "LEAN4_AND_PYTHON_VERIFIED"
placeholder: "C02"
lean_module: "Computation.BinaryCoding"
lean_file: "lean4/Computation/BinaryCoding.lean"
receipt: "dag/derivations/29_computation/evidence/lean_receipts/computation_binary_coding_verification.json"
parents:
  - "OWE-01"
  - "DER-26"
children:
  - "OWE-59"
python_checks:
  - "scripts/check_primitive_difference.py"
  - "tests/test_binary_coding_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-184: Binary Coding of Marks: Injective Word Codes and the Exact Fixed Width N <= 2^w

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

In lean4/Computation/BinaryCoding.lean (core-only reconstruction of TFQM@fdf9bbd6e793378f2fb11b0fc715c0a7fa3e1b4d:fm/lean/Studies/GenesisComputation.lean COMP-C8 codeWidth, bits, bits_injective, enc, encodeWord, decode_encode, encodeWord_injective, encodeMarks, encodeMarks_injective and the COMP-C8 minimality fence, with atlas/ANA-670-MARK-TO-COMPUTATION/papers/computation_proofs.md section 1.9; layer operational specification and structural obstruction, no physical reading): numbers below 2^w have w-bit codes computed by division (toBits, ofBits) with ofBits_toBits, toBits_ofBits, ofBits_lt, toBits_length, bitval and toBits_injective, using an own mod_two_mul (core Nat.mod_mul depends on Classical.choice). Floor, with task injective coding of N letters, comparison class fixed-width letter codes into Bool strings and cost measure the width w: an injective code of N letters at width w exists iff N <= 2^w (code_exists_of_le, le_of_code, code_exists_iff), so at N = 2^k the exact width is k (exact_width_pow) and the legacy width clog N + 1 is one more than needed for letter codes. For a supplied letter index below 2^w with a partial inverse (admission letter_enumeration), the word code is a monoid map (encWord_nil, encWord_append), has length w |word| (encWord_length), is decoded by a fuel-bounded decoder (decFuel_encWord, decWord_encWord) and is injective (encWord_injective); width 0 collapses words over one letter (width_zero_collapses), so for words the legacy width 1 at one letter is the least that decodes; relabelling the two digits by any injective map keeps the word code injective (encWord_marks_injective, admission two_separated_marks). Counting form only: no entropy or probability statement (that is owed, OWE-59).

## §2. Lean Correspondence

Module `Computation.BinaryCoding` in `lean4/Computation/BinaryCoding.lean`, receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_binary_coding_verification.json`: 19 theorems, axiom tally Quot.sound, propext: 14; none: 1; propext: 4. No `Classical.choice`, no `sorry`, no Mathlib.

Main statements (DERIVED):

- `code_exists_iff`
- `exact_width_pow`
- `encWord_injective`
- `decWord_encWord`
- `width_zero_collapses`

All 19 theorems of the receipt are bound to this node (surjective coverage).

## §3. Admissions, Neighbours and Labelled Claims

Admissions in the DAG: `S0_lean_core_host`.

Edges:

- from `OWE-01` (requires_admission): DER-184 names S0_lean_core_host, provided by OWE-01.
- from `DER-26` (derives): imports ProfilePreorderAndGenerator and uses pigeonhole_inj_le for the width floor.
- to `OWE-59` (motivates_bridge, OWED or OPEN): Shannon entropy and the coding theorems need a real-number host. the counting form of coding is carried; entropy needs real logarithms.

## §4. Legacy Differences and Falsification Boundary

New derivation; no legacy Lean is reconstructed.

Falsification boundary: the receipt fails if a theorem is removed, renamed or gains an axiom; the statement mutations in `tests/test_binary_coding_mutations.py` must each fail to compile (run with `OMEGA_TEST_LEAN_MUTATIONS=1`). Nothing here is stated about P versus NP beyond the declared model, and no physical reading is claimed.
