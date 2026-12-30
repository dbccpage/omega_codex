import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.ZariskiDensityLaurent

open Polynomial
open GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.PolynomialIdentityRootMultiplicity

theorem rootMultiplicity_prod_eq_sum₂ {ι : Type} (s : Finset ι) (f : ι → ℂ[X]) (h : ∀ i ∈ s, f i ≠ 0) (t : ℂ) : (∏ i ∈ s, f i).rootMultiplicity t = ∑ i ∈ s, (f i).rootMultiplicity t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : f a ≠ 0 := h a (Finset.mem_insert_self _ _)
    have h2 : ∀ i ∈ s, f i ≠ 0 := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, rootMultiplicity_mul (mul_ne_zero h1 (Finset.prod_ne_zero_iff.mpr h2)), ih h2]

theorem comp_ne {Q : ℂ[X]} (hQ : Q ≠ 0) {a : ℂ} (ha : a ≠ 0) : Q.comp (C a * X) ≠ 0 := by
  intro h
  apply hQ
  have : (Q.comp (C a * X)).comp (C a⁻¹ * X) = Q := by
    rw [comp_assoc]
    simp [← mul_assoc, ← C_mul, ha]
  rw [← this, h, zero_comp]

theorem rootMultiplicity_comp_scale₂ (P : ℂ[X]) {a : ℂ} (ha : a ≠ 0) (t : ℂ) : (P.comp (C a * X)).rootMultiplicity t = P.rootMultiplicity (a * t) := by
  have := rootMultiplicity_comp_C_mul_X_add_C P a 0 t (isUnit_iff_ne_zero.mpr ha)
  simpa using this

theorem rootMultiplicity_mul_prod_comp_scale₂ {n : ℕ} (A : ℂ[X]) (hA : A ≠ 0) (P : Fin n → ℂ[X]) (hP : ∀ j, P j ≠ 0) (β : Fin n → ℂ) (hβ : ∀ j, β j ≠ 0) (t : ℂ) :
    A * ∏ j, (P j).comp (C (β j) * X) ≠ 0 ∧ (A * ∏ j, (P j).comp (C (β j) * X)).rootMultiplicity t = A.rootMultiplicity t + ∑ j, (P j).rootMultiplicity (β j * t) := by
  have h1 : ∀ j ∈ (Finset.univ : Finset (Fin n)), (P j).comp (C (β j) * X) ≠ 0 := fun j _ => comp_ne (hP j) (hβ j)
  have h2 := mul_ne_zero hA (Finset.prod_ne_zero_iff.mpr h1)
  refine ⟨h2, ?_⟩
  rw [rootMultiplicity_mul h2, rootMultiplicity_prod_eq_sum₂ _ _ h1]
  congr 1
  exact Finset.sum_congr rfl fun j _ => rootMultiplicity_comp_scale₂ _ (hβ j) t

theorem main : St_pmul → IdentityOfEqualOrders := by
  intro hpmul n lam Γ P Q PΓ QΓ β ρ hlam hP hQ hPΓ hQΓ hβ hρ hrel hdiv
  have hL := fun t => rootMultiplicity_mul_prod_comp_scale₂ PΓ hPΓ P hP β hβ t
  have hR := fun t => rootMultiplicity_mul_prod_comp_scale₂ QΓ hQΓ Q hQ β hβ t
  obtain ⟨c, i, i', hc, hpoly⟩ := hpmul _ _ (hL 0).1 (hR 0).1 (by
    intro t ht
    rw [(hL t).2, (hR t).2]
    have h := hdiv t⁻¹ (inv_ne_zero ht)
    have e : ∀ j, (t⁻¹ / β j)⁻¹ = β j * t := fun j => by rw [inv_div, div_inv_eq_mul]
    simp only [e, inv_inv, Finset.sum_sub_distrib] at h
    have h' : ((PΓ.rootMultiplicity t + ∑ j, (P j).rootMultiplicity (β j * t) : ℕ) : ℤ) = ((QΓ.rootMultiplicity t + ∑ j, (Q j).rootMultiplicity (β j * t) : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast h')
  obtain ⟨R, hR'⟩ := (QΓ.roots.toFinset.image fun t => ‖t‖).exists_le
  have hR0 : ∀ t, ‖t‖ > R → QΓ.eval t ≠ 0 := by
    intro t ht h0
    have : ‖t‖ ≤ R := hR' _ (Finset.mem_image_of_mem _ (Multiset.mem_toFinset.mpr ((mem_roots hQΓ).mpr h0)))
    linarith
  have hl : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  have hR1 : 0 < |R| + 1 := by positivity
  refine ⟨c, i, i', min ρ (‖lam‖ / (|R| + 1)), lt_min hρ (div_pos hl hR1), fun x hx hxn => ?_⟩
  have h1 := hrel x hx (lt_of_lt_of_le hxn (min_le_left _ _))
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hT : ‖lam / x‖ > R := by
    have h2 : ‖x‖ < ‖lam‖ / (|R| + 1) := lt_of_lt_of_le hxn (min_le_right _ _)
    rw [norm_div, gt_iff_lt, lt_div_iff₀ hxp]
    rw [lt_div_iff₀ hR1] at h2
    have : R ≤ |R| := le_abs_self R
    nlinarith
  have h3 := congrArg (eval (lam / x)) hpoly
  simp only [eval_mul, eval_prod, eval_comp, eval_C, eval_X, eval_pow] at h3
  apply mul_left_cancel₀ (hR0 _ hT)
  rw [← h1] at h3
  linear_combination h3

end GeneralLinearForms.Proofs₂.PolynomialIdentityRootMultiplicity
