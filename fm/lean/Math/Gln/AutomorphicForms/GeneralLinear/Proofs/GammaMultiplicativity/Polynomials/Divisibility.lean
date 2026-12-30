import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.ZariskiDensityLaurent

open Polynomial
open GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.GammaPolynomialDivisibility

theorem rootMultiplicity_finset_prod₃ {ι : Type} (s : Finset ι) (f : ι → ℂ[X]) (h : ∀ i ∈ s, f i ≠ 0) (t : ℂ) : (∏ i ∈ s, f i).rootMultiplicity t = ∑ i ∈ s, (f i).rootMultiplicity t := by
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

theorem rootMultiplicity_comp_C_mul_X₂ (P : ℂ[X]) {a : ℂ} (ha : a ≠ 0) (t : ℂ) : (P.comp (C a * X)).rootMultiplicity t = P.rootMultiplicity (a * t) := by
  have := rootMultiplicity_comp_C_mul_X_add_C P a 0 t (isUnit_iff_ne_zero.mpr ha)
  simpa using this

theorem rootMultiplicity_mul_prod_comp₂ {n : ℕ} (A : ℂ[X]) (hA : A ≠ 0) (P : Fin n → ℂ[X]) (hP : ∀ j, P j ≠ 0) (β : Fin n → ℂ) (hβ : ∀ j, β j ≠ 0) (t : ℂ) :
    A * ∏ j, (P j).comp (C (β j) * X) ≠ 0 ∧ (A * ∏ j, (P j).comp (C (β j) * X)).rootMultiplicity t = A.rootMultiplicity t + ∑ j, (P j).rootMultiplicity (β j * t) := by
  have h1 : ∀ j ∈ (Finset.univ : Finset (Fin n)), (P j).comp (C (β j) * X) ≠ 0 := fun j _ => comp_ne (hP j) (hβ j)
  have h2 := mul_ne_zero hA (Finset.prod_ne_zero_iff.mpr h1)
  refine ⟨h2, ?_⟩
  rw [rootMultiplicity_mul h2, rootMultiplicity_finset_prod₃ _ _ h1]
  congr 1
  exact Finset.sum_congr rfl fun j _ => rootMultiplicity_comp_C_mul_X₂ _ (hβ j) t

theorem main : St_pdiv := by
  intro n lam Γ P Q PΓ QΓ β c₀ ρ hlam hP hQ hPΓ hQΓ hβ hρ hrel hI
  obtain ⟨i, i', ρ', hρ', hx⟩ := hI
  have hpoly : PΓ * (∏ j, (P j).comp (C (β j) * X)) * X ^ i = C c₀ * (QΓ * ∏ j, (Q j).comp (C (β j) * X)) * X ^ i' := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinf : (Set.range fun N : ℕ => lam * ((N : ℂ) + 1 + ((min ρ ρ')⁻¹ : ℝ))).Infinite := by
      apply Set.infinite_range_of_injective
      intro a b hab
      have := mul_left_cancel₀ hlam hab
      have h2 : (a : ℂ) = b := by linear_combination this
      exact_mod_cast h2
    refine hinf.mono ?_
    rintro _ ⟨N, rfl⟩
    have hm : 0 < min ρ ρ' := lt_min hρ hρ'
    have hr : (0 : ℝ) < (N : ℝ) + 1 + (min ρ ρ')⁻¹ := by positivity
    set y : ℂ := ((N : ℂ) + 1 + ((min ρ ρ')⁻¹ : ℝ)) with hy
    have hyr : y = (((N : ℝ) + 1 + (min ρ ρ')⁻¹ : ℝ) : ℂ) := by rw [hy]; push_cast; ring
    have hy0 : y ≠ 0 := by rw [hyr]; exact_mod_cast hr.ne'
    have hxn : ‖y⁻¹‖ < min ρ ρ' := by
      rw [norm_inv, hyr, Complex.norm_of_nonneg hr.le, inv_lt_comm₀ hr hm]
      linarith
    have e : lam / y⁻¹ = lam * y := by rw [div_inv_eq_mul]
    have h1 := hrel y⁻¹ (inv_ne_zero hy0) (lt_of_lt_of_le hxn (min_le_left _ _))
    have h2 := hx y⁻¹ (inv_ne_zero hy0) (lt_of_lt_of_le hxn (min_le_right _ _))
    rw [e] at h1 h2
    show eval (lam * y) _ = eval (lam * y) _
    simp only [eval_mul, eval_prod, eval_comp, eval_C, eval_X, eval_pow]
    rw [← h1]
    linear_combination (eval (lam * y) QΓ) * h2
  have hL := fun t => rootMultiplicity_mul_prod_comp₂ PΓ hPΓ P hP β hβ t
  have hR := fun t => rootMultiplicity_mul_prod_comp₂ QΓ hQΓ Q hQ β hβ t
  have hc : c₀ ≠ 0 := by
    intro h
    rw [h, C_0, zero_mul, zero_mul] at hpoly
    exact (mul_ne_zero (hL 0).1 (pow_ne_zero _ X_ne_zero)) hpoly
  refine ⟨hc, fun z hz => ?_⟩
  have ht : z⁻¹ ≠ 0 := inv_ne_zero hz
  have hX : ∀ a : ℕ, (X ^ a : ℂ[X]).rootMultiplicity z⁻¹ = 0 := fun a => rootMultiplicity_eq_zero (by rw [IsRoot.def, eval_pow, eval_X]; exact pow_ne_zero _ ht)
  have h := congrArg (rootMultiplicity z⁻¹) hpoly
  rw [rootMultiplicity_mul (mul_ne_zero (hL 0).1 (pow_ne_zero _ X_ne_zero)), hX, (hL _).2,
    rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc) (hR 0).1) (pow_ne_zero _ X_ne_zero)), hX,
    rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) (hR 0).1), rootMultiplicity_C, (hR _).2] at h
  have e : ∀ j, (z / β j)⁻¹ = β j * z⁻¹ := fun j => by rw [inv_div, div_eq_mul_inv]
  simp only [e, Finset.sum_sub_distrib]
  have h' : ((PΓ.rootMultiplicity z⁻¹ : ℤ) + ∑ j, ((P j).rootMultiplicity (β j * z⁻¹) : ℤ)) = (QΓ.rootMultiplicity z⁻¹ : ℤ) + ∑ j, ((Q j).rootMultiplicity (β j * z⁻¹) : ℤ) := by
    have : PΓ.rootMultiplicity z⁻¹ + ∑ j, (P j).rootMultiplicity (β j * z⁻¹) = QΓ.rootMultiplicity z⁻¹ + ∑ j, (Q j).rootMultiplicity (β j * z⁻¹) := by omega
    exact_mod_cast this
  linarith

end GeneralLinearForms.Proofs₂.GammaPolynomialDivisibility
