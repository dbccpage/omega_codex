# Items 1 and 2: normalised semantics and Clifford+CCZ map equivalence. Referee packet

Core Lean 4.33.0, axioms ⊆ {propext, Quot.sound}. Files are under `lean/`.

## Item 1: `Normalised.lean`
* `projEquivU q C1 C2 := projEquiv q C1 C2 && (N2 · 2^{h1} == N1 · 2^{h2})`. Here Ni is the Choi
  norm ‖run Ci‖² (an AQ evaluation) and hi = hCount Ci.
* `projEquivU_correct`: accepts iff C1 is not the zero map and ∃ a b ≠ 0 with
  a·run C1 = b·run C2 on all basis inputs and outputs, and |a|²·2^{h1} = |b|²·2^{h2}.
* Interpretation: U_C = run C / (√2)^{h(C)}, so U1 = z·U2 with z = (b/a)(√2)^{h2−h1}, and the second
  equation is exactly |z| = 1. No field containing √2 is defined, so the integer equation *is* the
  stated semantics.
* Fixtures: HH = I, (SH)³ = e^{iπ/4}I, S ≠ I.

## Item 2: `ChoiCCZ.lean`
* Clifford+CCZ circuits (`CCZCompiler.Gate`; CCZ needs distinct indices).
* `choiInnerCCZ_correct`: Σ_x Σ_y conj⟨y|C1|x⟩⟨y|C2|x⟩ equals `bookedEvalCQ` on one CQ presentation
  `bigCQ`, which carries both circuits' cubic terms. Each cubic term books one wire form.
* `bigCQ_book`: the number of booked forms is #CCZ1 + #CCZ2, so there are 2^(#CCZ1+#CCZ2) AQ
  branches.
* `projEquivCCZ_correct` (projective) and `projEquivCCZU_correct` (normalised, unit-modulus scalar)
  have the same statements as the Clifford versions.
* Fixtures: CCZ² = I, CCZ ≠ I, CCZ(0,1,2) = CCZ(2,0,1), Toffoli² = I. The last uses H on the target
  around CCZ.

## Questions
1. Is anything unsound, or mis-scoped? Consider especially:
   * whether the integer encoding of "unit-modulus scalar" is faithful (both directions);
   * whether the CCZ Choi presentation double-counts or mis-signs cubic terms (q2 + 3q1 with cubic
     parts even);
   * whether the "C1 nonzero" clause still matters;
   * whether the branch-count statement is an honest cost bound.
2. Independent check, if you can: compare `projEquivCCZU` with brute-force normalised matrices on
   small random Clifford+CCZ circuits (q ≤ 3).
3. Is this known? Is anything new beyond the formal artifact? What is the single most valuable next
   step?

Separate proved, imported and speculative. Under 450 words.
