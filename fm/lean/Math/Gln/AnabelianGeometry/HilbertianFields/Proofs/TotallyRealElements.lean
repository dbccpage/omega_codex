import Mathlib
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs.TotallyRealElements
open Polynomial IntermediateField
open scoped ComplexOrder

variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [Algebra.IsAlgebraic ℚ Ω]

theorem mem_adjoin_totallyReal_iff (a : Ω) : a ∈ adjoin ℚ {a : Ω | ((minpoly ℚ a).map (algebraMap ℚ ℝ)).Splits} ↔ ∀ φ : Ω →ₐ[ℚ] ℂ, (φ a).im = 0 := by
  have mm : ∀ p : ℚ[X], (p.map (algebraMap ℚ ℝ)).map (algebraMap ℝ ℂ) = p.map (algebraMap ℚ ℂ) := fun p => by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  refine ⟨fun h φ => ?_, fun h => subset_adjoin _ _ (Splits.of_splits_map (algebraMap ℝ ℂ) (IsAlgClosed.splits _) fun z hz => ?_)⟩
  · induction h using adjoin_induction with
    | mem x hx =>
      obtain ⟨r, hr⟩ := Splits.mem_range_of_isRoot hx (Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)))
        (i := algebraMap ℝ ℂ) (x := φ x) (by rw [mm, IsRoot, eval_map_algebraMap, aeval_algHom_apply, minpoly.aeval, map_zero])
      rw [← hr]
      exact Complex.ofReal_im r
    | algebraMap x => rw [φ.commutes]; simp
    | add x y _ _ hx hy => simp [hx, hy]
    | inv x _ hx => simp [Complex.inv_im, hx]
    | mul x y _ _ hx hy => simp [hx, hy]
  · have : z ∈ (minpoly ℚ a).rootSet ℂ := by
      rw [mm] at hz
      rw [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset]
      exact hz
    rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly ℂ a] at this
    obtain ⟨φ, rfl⟩ := this
    exact ⟨(φ a).re, Complex.ext (by simp) (by simp [h φ])⟩

theorem normal_and_pythagorean_of_totallyReal [IsAlgClosed Ω] (T : IntermediateField ℚ Ω) (h : ∀ a, a ∈ T ↔ ∀ φ : Ω →ₐ[ℚ] ℂ, (φ a).im = 0) :
    Normal ℚ T ∧ (∀ a ∈ T, a ^ 2 ≠ -1) ∧ ∀ a ∈ T, ∃ b ∈ T, b ^ 2 = 1 + a ^ 2 := by
  have : IsAlgClosure ℚ Ω := ⟨inferInstance, inferInstance⟩
  have n := (normal_iff_forall_map_le (K := T)).2 fun σ => by
    rintro _ ⟨a, ha, rfl⟩
    exact (h _).2 fun φ => (h a).1 ha (φ.comp σ)
  refine ⟨Subsingleton.elim T.algebra' (DivisionRing.toRatAlgebra : Algebra ℚ T) ▸ n, fun a ha e => ?_, fun a ha => ?_⟩
  · have := Complex.sq_nonneg_iff.2 ((h a).1 ha IsAlgClosed.lift)
    rw [← map_pow, e, map_neg, map_one] at this
    exact absurd (neg_nonneg.1 this) zero_lt_one.not_ge
  · obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (1 + a ^ 2) two_pos
    refine ⟨b, (h b).2 fun φ => Complex.sq_nonneg_iff.1 ?_, hb⟩
    rw [← map_pow, hb, map_add, map_one, map_pow]
    exact add_nonneg zero_le_one (Complex.sq_nonneg_iff.2 ((h a).1 ha φ))

end HilbertianFields.HilbertianProofs.TotallyRealElements
