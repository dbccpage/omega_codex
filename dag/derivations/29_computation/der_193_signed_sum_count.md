---
id: "DER-193"
code: "COMP-SIGNED-SUM-MODEL-COUNT"
title: "Signed Sums of F2 Polynomials Are Model Counts of a Parsimonious CNF"
stage: "07_computation"
status: "DERIVED"
status_detail: "LEAN4_AND_PYTHON_VERIFIED"
placeholder: "C10"
lean_module: "Computation.SignedSumCount"
lean_file: "../../../fm/lean/Math/Computation/SignedSumCount.lean"
receipt: "dag/derivations/29_computation/evidence/lean_receipts/computation_signed_sum_count_verification.json"
parents:
  - "OWE-01"
  - "DER-01"
children:
  - "OWE-52"
python_checks:
  - "scripts/check_primitive_difference.py"
  - "tests/test_signed_sum_count_mutations.py"
  - "scripts/check_complexity_small_instances.py"
  - "tests/test_complexity_small_instances.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-193: Signed Sums of F2 Polynomials Are Model Counts of a Parsimonious CNF

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

In ../../../fm/lean/Math/Computation/SignedSumCount.lean (core-only reconstruction of omega_codex@416cd75:atlas/computation_complexity_pvnp/p_vs_np_and_eth_from_genesis.md Sec 5.3 Prop 5.1 and atlas/archive/090_computation_complexity_pvnp/checks/complexity_checks.py sign_sum, cnf_for_zero_set, count_models, check_sign_sum_reduction; TFQM@fdf9bbd6e793378f2fb11b0fc715c0a7fa3e1b4d holds no Lean or Python for this proposition; layer formal distinction, no complexity or physical reading): for an F2 polynomial p given as a list of m monomials (lists of variable indices) on n variables, the CNF cnf n p of the checks script over n + 2m variables (y_j forced to the j-th monomial product by not y_j or x_i and y_j or the negated x_i, z_0 = y_0 and z_j = z_{j-1} xor y_j by four width-3 clauses, the unit clause not z_{m-1}, no clause when m = 0) has every clause of width at most max (degree p + 1) 3, where degree p is the syntactic degree (the length of the longest monomial list, repeated indices counted), so at most 4 for syntactic degree at most 3 (cnf_width, cnf_width_four), every literal below n + 2m for well-formed p (cnf_vars), exactly sum_j (|mono_j| + 1) + (4m - 1) clauses for m >= 1 and none for m = 0 (cnf_length), hence at most 8m - 1 and so at most the note's 8m + 1 for syntactic degree at most 3 (cnf_length_le); for x of length n and parts ys, zs of length m, x ++ ys ++ zs satisfies cnf n p iff ys and zs are the forced values and p(x) = false (cnf_sat_iff, cnf_sat_iff_forced), so every model is determined by its x part and each x has exactly one satisfying extension when p(x) = false and none when p(x) = true (extensions_count); no explicit bijection between models and zeros is stated, what is carried is this determination plus equal counts; over the explicit enumeration allVecs, in which each vector of length k occurs exactly once (mem_allVecs, count_allVecs, length_allVecs), #models(cnf n p) = #{x : p x = false} (models_eq_zeros) and the signed sum S(p) = sum_x (-1)^{p x} in Int equals 2 #zeros - 2^n = 2 #models - 2^n (signedSum_eq_zeros, signedSum_eq_models). Fixtures (decided): the CNF of x0x1x2 equals the checks script's output literal for literal (x012_cnf), with 5 variables, 7 clauses, a width-4 clause, 7 models and S = 6 (x012_counts); x0x1x2 + x0x1 + x2 has 9 variables, 20 clauses, 3 models, S = -2 (mixed_counts); m = 0 (empty_poly); the empty monomial, value 1, is handled with no model and S = -2 (constant_monomial). Negative fixtures: an index >= n gives 2 models against 1 zero (needs_wellFormed), a satisfying assignment with a y part other than the forced one (needs_wellFormed_parsimony) and a literal beyond the declared variables (needs_wellFormed_vars); a longer x breaks parsimony (needs_length_x) and gives a zero with 2 satisfying extensions (needs_length_x_ext); a y or z part of the wrong length satisfies the CNF without being forced (needs_length_y, needs_length_z); an assignment longer than n + 2m satisfies the CNF without the forced form (needs_length_a); syntactic degree 4 gives a width-5 clause and 8 clauses for m = 1 (degree_four_exceeds). Differences from the source: the note's 8m + 1 is loose, the construction has at most 8m - 1, attained by x0x1x2, and the exact count is stated; the width is stated as max (degree + 1) 3 in general, with degree the syntactic degree, which is stricter than the polynomial degree on monomials with repeated indices; the note's bijection is carried as determination of each model by its x part plus equal counts; no constant-term hypothesis is needed; well-formedness of indices is an explicit hypothesis; the statements hold for all n, not only the 80 random instances of the checks. No minimum is claimed: the counts are upper bounds on the size of this one construction. Imported, cited only: degree-2 signed sums in polynomial time (Dickson; Ehrenfeucht-Karpinski 1990), #P-hardness of degree-3 signed sums and their Hadamard-CCZ amplitude reading (Dawson et al. 2005; Montanaro 2017). The reported ETH refutation and Conditional 5.2 are not used. The note's remark that a constant term only changes the sign is not carried. Admissions: Lean core host, chosen encoding (Nat indices, Nat x Bool literals, List Bool assignments read with default false, the checks script's variable layout), explicit enumeration allVecs, Int signed sum. OPEN/OWED: any counting algorithm and its cost, the imported hardness results.

## §2. Lean Correspondence

Module `Computation.SignedSumCount` in `../../../fm/lean/Math/Computation/SignedSumCount.lean`, receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_signed_sum_count_verification.json`: 60 theorems, axiom tally Quot.sound, propext: 34; none: 1; propext: 25. No `Classical.choice`, no `sorry`, no Mathlib.

Main statements (DERIVED):

- `cnf_width`
- `cnf_width_four`
- `cnf_vars`
- `cnf_length`
- `cnf_length_le`
- `cnf_sat_iff`
- `cnf_sat_iff_forced`
- `extensions_count`
- `models_eq_zeros`
- `signedSum_eq_zeros`
- `signedSum_eq_models`
- `x012_cnf`
- `x012_counts`
- `needs_wellFormed`
- `needs_length_x`
- `needs_wellFormed_parsimony`
- `needs_length_y`
- `needs_length_z`
- `needs_length_x_ext`
- `needs_length_a`
- `degree_four_exceeds`

All 60 theorems of the receipt are bound to this node (surjective coverage).

## §3. Admissions, Neighbours and Labelled Claims

Admissions in the DAG: `S0_lean_core_host`.

Named modelling inputs (hypotheses or declared carriers, not Lean axioms):

- S0_lean_core_host
- chosen encoding: Nat indices, Nat x Bool literals, List Bool assignments read by lookup with default false, the checks script's variable layout
- explicit enumeration allVecs of Boolean vectors
- signed sum carried in Int
- imported (docstring only): Dickson / Ehrenfeucht-Karpinski 1990 degree-2 case; Dawson et al. 2005 and Montanaro 2017 #P-hardness of degree 3 and the Hadamard-CCZ reading

Edges:

- from `OWE-01` (requires_admission): DER-193 names S0_lean_core_host, provided by OWE-01.
- from `DER-01` (extends_to): F2 sums are the difference of DER-01 iterated; cited, not imported.
- to `OWE-52` (motivates_bridge, IMPORTED): Cook-Levin: SAT is NP-complete under the Turing cost model (imported). the signed-sum CNF is read against NP-completeness only through the imported Cook-Levin theorem.

## §4. Legacy Differences and Falsification Boundary

The note's clause bound 8m + 1 is loose: the construction has at most 8m - 1 clauses (attained by x0x1x2) and the exact count sum_j (|mono_j|+1) + 4m - 1 is stated. Width is stated as max (degree + 1) 3 in general, degree being the syntactic degree (longest monomial list, repeated indices counted), with a degree-4 countermodel to the width-4 bound. The note's bijection is carried as: each model is determined by its x part, and the counts are equal; no explicit bijection is stated. The note's remark that a constant term only changes the sign is not carried. The note's 'no constant term' hypothesis is not needed (the empty monomial is forced true) and is not assumed. Index well-formedness is explicit, with countermodels. The checks test 80 random instances with n <= 4 and m <= 3; the Lean statements hold for every n and every polynomial. Imported hardness and the reported ETH material are not carried.

Falsification boundary: the receipt fails if a theorem is removed, renamed or gains an axiom; the statement mutations in `tests/test_signed_sum_count_mutations.py` must each fail to compile (run with `OMEGA_TEST_LEAN_MUTATIONS=1`). Nothing here is stated about P versus NP beyond the declared model, and no physical reading is claimed.
