import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Reduction
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Weight.Steinitz

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count.Relations
open Matrix Polynomial

variable {p a g r : ℕ}

theorem irreducible_cyclotomic [hp : Fact p.Prime] (ha : 0 < a) :
    Irreducible (cyclotomic (p ^ a) ℚ_[p]) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 ha
  rw [← map_cyclotomic _ (algebraMap ℤ_[p] ℚ_[p]),
    ← (cyclotomic.monic _ _).irreducible_iff_irreducible_map_fraction_map,
    ← MulEquiv.irreducible_iff (algEquivAevalXAddC (1 : ℤ_[p]))]
  change Irreducible ((cyclotomic _ ℤ_[p]).comp (X + C 1))
  have monic := (cyclotomic.monic (p ^ (n + 1)) ℤ_[p]).comp_X_add_C 1
  have prime := (Ideal.span_singleton_prime (PadicInt.prime_p (p := p)).ne_zero).2 PadicInt.prime_p
  have weak : ((cyclotomic (p ^ (n + 1)) ℤ_[p]).comp (X + C 1)).IsWeaklyEisensteinAt
      (.span {(p : ℤ_[p])}) := by
    simpa [Polynomial.map_comp, Ideal.map_span] using
      (cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt p n).isWeaklyEisensteinAt.map
        (Int.castRingHom ℤ_[p])
  refine (monic.isEisensteinAt_of_mem_of_notMem prime.ne_top weak.mem ?_).irreducible prime
    monic.isPrimitive ?_
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, sq]
    simpa [coeff_zero_eq_eval_zero] using
      mt (PadicInt.irreducible_p.squarefree (p : ℤ_[p])) PadicInt.irreducible_p.not_isUnit
  · rw [natDegree_comp, natDegree_X_add_C, natDegree_cyclotomic]
    simp [hp.out.pos]

open IntermediateField in
theorem exists_algEquiv_primitiveRoot [Fact p.Prime] (ha : 0 < a) {ζ ζ' : ℂ_[p]}
    (h : IsPrimitiveRoot ζ (p ^ a)) (h' : IsPrimitiveRoot ζ' (p ^ a)) :
    ∃ σ : ℂ_[p] ≃ₐ[ℚ_[p]] ℂ_[p], σ ζ = ζ' := by
  have integral : IsIntegral ℚ_[p] ζ := .of_pow (NeZero.pos (p ^ a)) (h.pow_eq_one ▸ isIntegral_one)
  have := isAlgebraic_adjoin_simple integral
  have root : ζ' ∈ (minpoly ℚ_[p] ζ).aroots ℂ_[p] := by
    rw [← h.minpoly_eq_cyclotomic_of_irreducible (irreducible_cyclotomic ha), aroots_def, map_cyclotomic,
      mem_roots (cyclotomic_ne_zero _ _)]
    exact h'.isRoot_cyclotomic (NeZero.pos _)
  obtain ⟨σ, hσ⟩ := Bound.Weight.exists_algEquiv_extend _
    ((algHomAdjoinIntegralEquiv ℚ_[p] integral).symm ⟨ζ', root⟩)
  exact ⟨σ, (hσ (AdjoinSimple.gen _ ζ)).trans (algHomAdjoinIntegralEquiv_symm_apply_gen _ _ _)⟩

theorem idempotent_eq {Ω : Mat g ℂ} (R : Summand Ω r) {ψ : Mat (g + g) ℂ} {ζ : ℂ} {q : ℂ[X]}
    (kills : aeval ψ ((X - C ζ) * q) = 0) (simple : q.eval ζ ≠ 0) (left : R.proj * ψ = ζ • R.proj)
    (right : ∀ x, ψ *ᵥ x = ζ • x → ∃ v, R.incl *ᵥ v = x) :
    R.incl * R.proj = aeval ψ (C (q.eval ζ)⁻¹ * q) := by
  have linear : aeval ψ (X - C ζ) = ψ - ζ • 1 := by simp [Algebra.algebraMap_eq_smul_one]
  have value : R.proj * aeval ψ q = q.eval ζ • R.proj := by
    conv_lhs => rw [← modByMonic_add_div q (X - C ζ), map_add, map_mul, linear]
    simp [Matrix.mul_add, ← Matrix.mul_assoc, Matrix.mul_sub, left, Algebra.algebraMap_eq_smul_one]
  rw [map_mul, linear, sub_mul, sub_eq_zero] at kills
  have fixed : R.incl * (R.proj * aeval ψ q) = aeval ψ q := ext_iff_mulVec.2 fun x => by
    obtain ⟨v, hv⟩ := right (aeval ψ q *ᵥ x) (by simp [kills, smul_mulVec])
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hv, mulVec_mulVec v, R.proj_mul_incl, one_mulVec]
  rw [← smul_eq_C_mul, map_smul, ← fixed, value, Matrix.mul_smul, inv_smul_smul₀ simple]

theorem exists_primitiveRoot [Fact p.Prime] {Ω : Mat g ℂ} {R : Summand Ω r} (h : R.IsCyclotomic p) :
    ∃ (a : ℕ) (ζ : ℂ), 0 < a ∧ IsPrimitiveRoot ζ (p ^ a) ∧
      ∀ c c' : ℂ →+* ℂ, c ζ = c' ζ → (R.incl * R.proj).map c = (R.incl * R.proj).map c' := by
  obtain ⟨φ, a, N, ζ, ha, hN, -, hζ, kills, left, right⟩ := h
  have ne : (N : ℂ) ≠ 0 := mod_cast hN.ne'
  have root := hζ.isRoot_cyclotomic (NeZero.pos _)
  have simple : (cyclotomic (p ^ a) ℂ /ₘ (X - C ζ)).eval ζ ≠ 0 := by
    have := (separable_cyclotomic (p ^ a) ℂ).aeval_derivative_ne_zero root
    rw [← divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative _ ζ] at this
    simpa using this
  rw [← mul_divByMonic_eq_iff_isRoot.2 root] at kills
  have formula := idempotent_eq R kills simple (by simp [left, smul_smul, ne]) fun x hx =>
    (right x).1 (by rw [mul_smul, ← hx, smul_mulVec, smul_inv_smul₀ ne])
  have conjugate (c : ℂ →+* ℂ) (q : ℂ[X]) : (aeval ((N : ℂ)⁻¹ • φ.map (Int.cast : ℤ → ℂ)) q).map c =
      aeval ((N : ℂ)⁻¹ • φ.map (Int.cast : ℤ → ℂ)) (q.map c) := by
    rw [← RingHom.mapMatrix_apply, map_aeval_eq_aeval_map (φ := c)
      (by ext; simp [algebraMap_matrix_apply, apply_ite c])]
    simp [Matrix.map_smul', Function.comp_def]
  refine ⟨a, ζ, ha, hζ, fun c c' e => ?_⟩
  simp only [formula, conjugate, Polynomial.map_mul, map_C, map_inv₀, ← eval_map_apply,
    map_divByMonic _ (monic_X_sub_C ζ), map_cyclotomic, Polynomial.map_sub, map_X, e]

end MainClauses.AnabelianReciprocity.ProP.Count.Relations
