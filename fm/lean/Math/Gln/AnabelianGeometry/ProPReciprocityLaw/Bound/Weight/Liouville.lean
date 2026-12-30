import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Weight.Criterion
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Weight.Cauchy
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Weight.Steinitz
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Approximate.Newton

set_option autoImplicit false

open MvPolynomial

namespace MainClauses.AnabelianReciprocity.ProP.Bound

variable {σ K : Type} [Field K] {H p s ρ Δ : ℕ} [Fact p.Prime] {io : K →+* ℂ_[p]} {t : σ → ℂ_[p]}
  {α : ℂ_[p]}

theorem Weight.injective_eval₂Hom_int (hind : AlgebraicIndependent ℚ t) :
    Function.Injective (eval₂Hom (Int.castRingHom ℂ_[p]) t) := by
  convert Function.Injective.comp hind (map_injective _ (algebraMap ℤ ℚ).injective_int)
  ext P
  rw [Function.comp_apply, aeval_def, eval₂_map, Subsingleton.elim (RingHom.comp _ _)
    (Int.castRingHom _), coe_eval₂Hom]

theorem Weight.encard_conjugates_le [NumberField K]
    (hΔ : ((fun τ : ℂ_[p] ≃+* ℂ_[p] => τ α) '' fixing io t).encard ≤ Δ) :
    ((fun τ : ℂ_[p] ≃+* ℂ_[p] => τ α) '' {τ | ∀ i, τ (t i) = t i}).encard ≤
      (Module.finrank ℚ K * Δ : ℕ) := by
  let g := Function.invFunOn (fun τ : ℂ_[p] ≃+* ℂ_[p] => τ.toRingHom.comp io)
    {τ | ∀ i, τ (t i) = t i}
  refine le_trans (Set.encard_le_encard ?_) ((Set.encard_image_le (fun z => g z.1 z.2)
    (Set.univ ×ˢ ((fun τ : ℂ_[p] ≃+* ℂ_[p] => τ α) '' fixing io t))).trans ?_)
  · rintro _ ⟨τ, hτ, rfl⟩
    obtain ⟨h1, h2⟩ := Function.invFunOn_pos
      (f := fun τ : ℂ_[p] ≃+* ℂ_[p] => τ.toRingHom.comp io) ⟨τ, hτ, rfl⟩
    exact ⟨(τ.toRingHom.comp io, _), ⟨trivial, τ.trans (g (τ.toRingHom.comp io)).symm,
      ⟨fun y => (RingEquiv.symm_apply_eq _).2 (RingHom.congr_fun h2 y).symm,
        fun i => (RingEquiv.symm_apply_eq _).2 ((hτ i).trans (h1 i).symm)⟩, rfl⟩, by simp⟩
  · rw [Set.encard_prod, Set.encard_univ, ENat.card_eq_coe_fintype_card,
      NumberField.Embeddings.card, Nat.cast_mul]
    gcongr

theorem Weight.norm_eval₂Hom_le_one (ht : ∀ i, ‖t i‖ ≤ 1) (P : MvPolynomial σ ℤ) :
    ‖eval₂Hom (Int.castRingHom ℂ_[p]) t P‖ ≤ 1 := by
  simpa [aeval_def, Subsingleton.elim _ (Int.castRingHom ℂ_[p])] using
    Approximate.norm_aeval_le_one ht P

variable [Fintype σ]

theorem HasWeight.norm_le_one (hα : HasWeight t H α) (ht : ∀ i, ‖t i‖ ≤ 1) : ‖α‖ ≤ 1 := by
  let v := NormedField.valuation (K := ℂ_[p])
  obtain ⟨P, hP, h⟩ := hα.isIntegralElem
  let f := (eval₂Hom (Int.castRingHom ℂ_[p]) t).codRestrict v.integer
    (Weight.norm_eval₂Hom_le_one ht)
  exact (Valuation.integer.integers v).mem_of_integral
    ⟨P.map f, hP.map f, (Polynomial.eval₂_map _ _ _).trans h⟩

theorem HasWeight.liouville_of_natDegree_le (hα : HasWeight t H α) (h0 : α ≠ 0)
    (hind : AlgebraicIndependent ℚ t) (ht : ∀ i, ‖t i‖ ≤ 1) (hfree : IsFree t s ρ)
    {Q : Polynomial (MvPolynomial σ ℤ)} (hQ0 : Q ≠ 0) (hQ : Q.natDegree ≤ Δ)
    (hQα : Q.eval₂ (eval₂Hom (Int.castRingHom ℂ_[p]) t) α = 0) (hs : 2 * Δ * H ≤ s) :
    ((p : ℝ) ^ ρ)⁻¹ ≤ ‖α‖ := by
  have hα1 := hα.norm_le_one ht
  let := (eval₂Hom (Int.castRingHom ℂ_[p]) t).toAlgebra
  have : FaithfulSMul (MvPolynomial σ ℤ) ℂ_[p] :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Weight.injective_eval₂Hom_int hind)
  have hi : IsIntegral (MvPolynomial σ ℤ) α := hα.isIntegralElem
  obtain ⟨P, -, hPα, hb⟩ := hα
  let M := minpoly (MvPolynomial σ ℤ) α
  have hdeg : M.natDegree ≤ Δ :=
    (Polynomial.natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd hi hQα) hQ0).trans hQ
  have hsize : 2 * (H * M.natDegree) ≤ s := by nlinarith
  have hg := Weight.norm_eval₂_coeff_le (P := M) (minpoly.monic hi) (fun u z hz => hb u z
    (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _
      (minpoly.isIntegrallyClosed_dvd hi hPα) hz)) 0
  have hM : SizeLE s (M.coeff 0) := by
    refine ⟨(Weight.totalDegree_le_of_growth (Int.castRingHom ℂ).injective_int (Nat.cast_nonneg _)
      hg).trans (by rw [Nat.sub_zero]; omega), fun μ => ?_⟩
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one] at hg
    have := (Weight.norm_coeff_le_of_growth hg μ).trans (pow_le_pow_right₀ one_le_two hsize)
    rw [eq_intCast, Complex.norm_intCast] at this
    exact mod_cast this
  have e : α * M.divX.aeval α + eval₂Hom (Int.castRingHom ℂ_[p]) t (M.coeff 0) = 0 := by
    have := (congrArg (Polynomial.aeval α) M.X_mul_divX_add).trans (minpoly.aeval _ α)
    rwa [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at this
  have hM0 : M.coeff 0 ≠ 0 := fun h => by
    rw [h, map_zero, add_zero, mul_eq_zero_iff_left h0] at e
    have hX : M.divX = 0 := Polynomial.eq_zero_of_dvd_of_degree_lt
      (minpoly.isIntegrallyClosed_dvd hi e) (Polynomial.degree_divX_lt (minpoly.ne_zero hi))
    rw [Polynomial.divX_eq_zero_iff, h, map_zero] at hX
    exact minpoly.ne_zero hi hX
  refine (hfree _ hM0 hM).trans ?_
  rw [aeval_eq_eval₂Hom, Subsingleton.elim (algebraMap ℤ ℂ_[p]) (Int.castRingHom _),
    eq_neg_of_add_eq_zero_right e, norm_neg, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  refine Approximate.norm_mul_le_of_le_one le_rfl
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => ?_)
  exact Approximate.norm_mul_le_of_le_one (Weight.norm_eval₂Hom_le_one ht _)
    ((norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hα1))

theorem HasWeight.liouville [NumberField K] (hα : HasWeight t H α) (h0 : α ≠ 0)
    (hind : AlgebraicIndependent ℚ t) (ht : ∀ i, ‖t i‖ ≤ 1) (hfree : IsFree t s ρ)
    (hΔ : ((fun τ : ℂ_[p] ≃+* ℂ_[p] => τ α) '' fixing io t).encard ≤ Δ)
    (hs : 2 * (Module.finrank ℚ K * Δ) * H ≤ s) : ((p : ℝ) ^ ρ)⁻¹ ≤ ‖α‖ := by
  let := (eval₂Hom (Int.castRingHom ℂ_[p]) t).toAlgebra
  have : FaithfulSMul (MvPolynomial σ ℤ) ℂ_[p] :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Weight.injective_eval₂Hom_int hind)
  have hi : IsIntegral (MvPolynomial σ ℤ) α := hα.isIntegralElem
  let := FractionRing.liftAlgebra (MvPolynomial σ ℤ) ℂ_[p]
  refine hα.liouville_of_natDegree_le h0 hind ht hfree (minpoly.ne_zero hi) ?_
    (minpoly.aeval _ α) hs
  have := le_trans (Weight.natDegree_minpoly_le_encard (F := FractionRing (MvPolynomial σ ℤ))
    hi.tower_top fun τ => ?_) (Weight.encard_conjugates_le hΔ)
  · rwa [minpoly.isIntegrallyClosed_eq_field_fractions' _ hi, (minpoly.monic hi).natDegree_map,
      Nat.cast_le] at this
  refine ⟨τ.toRingEquiv, fun i => ?_, rfl⟩
  rw [← eval₂Hom_X' (Int.castRingHom ℂ_[p]) t i]
  exact (τ.restrictScalars (MvPolynomial σ ℤ)).commutes (X i)

end MainClauses.AnabelianReciprocity.ProP.Bound
