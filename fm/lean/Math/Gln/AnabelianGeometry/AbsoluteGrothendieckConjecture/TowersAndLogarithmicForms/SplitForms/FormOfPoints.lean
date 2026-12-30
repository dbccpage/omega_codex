import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.SplitForms.Basic

namespace AbsoluteGrothendieck.CrossedProductTowers.SplitForms
open AbsoluteGrothendieck.L0 MvPolynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] {n : ℕ}

theorem sum_mul_smul_apply₂ (t z : Fin n → Ω) (a : Ω) : ∑ j, t j * (a • z) j = a * ∑ j, t j * z j := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem supp_smul_of_ne_zero {Ch : BigradedPolynomial p n} {z : Fin n → Ω} {a : Ω} (ha : a ≠ 0) (h : Supp p Ch z) : Supp p Ch (a • z) :=
  fun t w ht hw => h t w (by rw [sum_mul_smul_apply₂] at ht; exact (mul_eq_zero.mp ht).resolve_left ha)
    (by rw [sum_mul_smul_apply₂] at hw; exact (mul_eq_zero.mp hw).resolve_left ha)

theorem exists_hyperplane_chAt_ne_zero {δ : ℕ} {Ch : BigradedPolynomial p n} (h0 : Ch ≠ 0) (hs : IsSymmetricUpToScalar p Ch)
    (hf : ∀ t : Fin n → Ω, polynomialInSecondVariables p Ch t ≠ 0 → ∃ (c : Ω) (y : Fin δ → Fin n → Ω),
      polynomialInSecondVariables p Ch t = linProd c y ∧ ∀ i, ∑ j, t j * y i j = 0)
    {y : Fin n → Ω} (hy : y ≠ 0) : ∃ t : Fin n → Ω, ∑ j, t j * y j = 0 ∧ polynomialInSecondVariables p Ch t ≠ 0 := by
  have : Infinite Ω := Infinite.of_injective _ (algebraMap ℂ_[p] Ω).injective
  by_contra H
  push Not at H
  obtain ⟨c0, hc0, hsw⟩ := exists_aeval_swap_eq_mul (Ω := Ω) hs
  obtain ⟨t0, w0, h1⟩ := exists_aeval_bigraded_ne_zero (Ω := Ω) h0
  have ht0 : polynomialInSecondVariables p Ch t0 ≠ 0 := fun h => h1 (by rw [← eval_chAt₂, h, map_zero])
  obtain ⟨c, yy, he, hperp⟩ := hf t0 ht0
  obtain ⟨hc, hyy⟩ := ne_zero_of_linProd_ne_zero₂ (he ▸ ht0)
  obtain ⟨i, la, hla⟩ := exists_factor_smul_of_vanishing_on_hyperplane hy yy hyy (fun w hw => by
    have h2 : MvPolynomial.eval t0 (polynomialInSecondVariables p Ch w) = 0 := by rw [H w hw, map_zero]
    rw [eval_chAt₂, hsw] at h2
    have h3 : MvPolynomial.aeval (Sum.elim t0 w) Ch = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd ((map_eq_zero_iff _ (algebraMap ℂ_[p] Ω).injective).mp h) hc0
      · exact h
    rw [← eval_chAt₂, he, eval_linProd₂] at h3
    exact (mul_eq_zero.mp h3).resolve_left hc)
  apply ht0; apply H
  rw [hla, sum_mul_smul_apply₂, hperp i, mul_zero]

theorem factor_smul_iff_hyperplane_and_supp {δ : ℕ} {Ch : BigradedPolynomial p n} (hF : SplitsOnHyperplanes p Ω δ Ch) {t : Fin n → Ω} {c : Ω} {y : Fin δ → Fin n → Ω}
    (ht : polynomialInSecondVariables p Ch t ≠ 0) (he : polynomialInSecondVariables p Ch t = linProd c y) {y' : Fin n → Ω} (hy' : y' ≠ 0) :
    (∃ i, ∃ la : Ω, y' = la • y i) ↔ ∑ j, t j * y' j = 0 ∧ Supp p Ch y' := by
  have : Infinite Ω := Infinite.of_injective _ (algebraMap ℂ_[p] Ω).injective
  obtain ⟨c', y'', he', hi'⟩ := hF.2.2.2 t ht
  obtain ⟨hc, hy⟩ := ne_zero_of_linProd_ne_zero₂ (he ▸ ht)
  obtain ⟨hc', hy''⟩ := ne_zero_of_linProd_ne_zero₂ (he' ▸ ht)
  constructor
  · rintro ⟨i, la, hla⟩
    have hla0 : la ≠ 0 := by rintro rfl; apply hy'; rw [hla, zero_smul]
    obtain ⟨k, mu, hmu⟩ := exists_factor_smul_of_vanishing_on_hyperplane (hy i) y'' hy'' (fun w hw => by
      have h1 : MvPolynomial.eval w (polynomialInSecondVariables p Ch t) = 0 := by
        rw [he, eval_linProd₂, Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
        rw [Finset.sum_congr rfl fun j _ => mul_comm _ _]; exact hw
      rw [he', eval_linProd₂] at h1
      exact (mul_eq_zero.mp h1).resolve_left hc')
    have hmu0 : mu ≠ 0 := by rintro rfl; apply hy i; rw [hmu, zero_smul]
    rw [hla, hmu, smul_smul]
    exact ⟨by rw [sum_mul_smul_apply₂, (hi' k).1, mul_zero], supp_smul_of_ne_zero (mul_ne_zero hla0 hmu0) (hi' k).2⟩
  · rintro ⟨h1, h2⟩
    exact exists_factor_smul_of_vanishing_on_hyperplane hy' y hy (fun w hw => by
      have := h2 t w h1 hw
      rw [← eval_chAt₂, he, eval_linProd₂] at this
      exact (mul_eq_zero.mp this).resolve_left hc)

theorem chowFormSupportEq_holds : ChowFormSupportEq p := by
  intro Ω _ _ _ n δ Ch Y h0 hb hs hY
  have : Infinite Ω := Infinite.of_injective _ (algebraMap ℂ_[p] Ω).injective
  have hYS : ∀ y' : Fin n → Ω, y' ≠ 0 → y' ∈ Y → Supp p Ch y' := by
    intro y' hy' hyY t w ht hw
    by_cases hc : polynomialInSecondVariables p Ch t = 0
    · rw [← eval_chAt₂, hc, map_zero]
    obtain ⟨c, y, he, hiff⟩ := hY t hc
    obtain ⟨i, la, hla⟩ := (hiff y' hy').mpr ⟨ht, hyY⟩
    have hla0 : la ≠ 0 := by rintro rfl; apply hy'; rw [hla, zero_smul]
    rw [← eval_chAt₂, he, eval_linProd₂, Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    rw [hla, sum_mul_smul_apply₂] at hw
    rw [Finset.sum_congr rfl fun j _ => mul_comm _ _]
    exact (mul_eq_zero.mp hw).resolve_left hla0
  have hfac : ∀ t : Fin n → Ω, polynomialInSecondVariables p Ch t ≠ 0 → ∃ (c : Ω) (y : Fin δ → Fin n → Ω),
      polynomialInSecondVariables p Ch t = linProd c y ∧ ∀ i, ∑ j, t j * y i j = 0 ∧ Supp p Ch (y i) := by
    intro t ht
    obtain ⟨c, y, he, hiff⟩ := hY t ht
    obtain ⟨-, hy⟩ := ne_zero_of_linProd_ne_zero₂ (he ▸ ht)
    refine ⟨c, y, he, fun i => ?_⟩
    obtain ⟨h1, h2⟩ := (hiff (y i) (hy i)).mp ⟨i, 1, (one_smul _ _).symm⟩
    exact ⟨h1, hYS _ (hy i) h2⟩
  refine ⟨⟨h0, hb, hs, hfac⟩, fun y' hy' => ⟨fun hS => ?_, hYS y' hy'⟩⟩
  obtain ⟨t, ht, htc⟩ := exists_hyperplane_chAt_ne_zero h0 hs (fun t ht => by
    obtain ⟨c, y, he, hi⟩ := hfac t ht; exact ⟨c, y, he, fun i => (hi i).1⟩) hy'
  obtain ⟨c, y, he, hiff⟩ := hY t htc
  obtain ⟨hc, hy⟩ := ne_zero_of_linProd_ne_zero₂ (he ▸ htc)
  obtain ⟨i, la, hla⟩ := exists_factor_smul_of_vanishing_on_hyperplane hy' y hy (fun w hw => by
    have := hS t w ht hw
    rw [← eval_chAt₂, he, eval_linProd₂] at this
    exact (mul_eq_zero.mp this).resolve_left hc)
  exact ((hiff y' hy').mp ⟨i, la, hla⟩).2

end
end AbsoluteGrothendieck.CrossedProductTowers.SplitForms
