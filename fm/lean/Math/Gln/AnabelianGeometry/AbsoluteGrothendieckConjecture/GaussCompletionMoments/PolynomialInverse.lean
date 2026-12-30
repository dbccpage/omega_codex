import Mathlib

noncomputable section

theorem exists_aeval_mul_eq_neg_algebraMap_of_root {H : Type*} [Field H] (F : Subfield H) (Q : Polynomial H) (hQ : Q ≠ 0)
    (hF : ∀ i, Q.coeff i ∈ F) :
    ∃ R : Polynomial F, ∃ a : F, a ≠ 0 ∧ ∀ x : H, x ≠ 0 → Q.eval x = 0 →
      Polynomial.aeval x R * x = - algebraMap F H a := by
  obtain ⟨QF, hQF⟩ : Q ∈ Polynomial.lifts (algebraMap F H) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, hF n⟩, rfl⟩
  have hQF0 : QF ≠ 0 := by
    rintro rfl
    exact hQ (by rw [← hQF, map_zero])
  obtain ⟨q, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd QF hQF0 0
  refine ⟨q.divX, q.coeff 0, ?_, ?_⟩
  · intro h
    apply hnd
    simp [Polynomial.X_dvd_iff, h]
  · intro x hx hQx
    have h1 : Polynomial.aeval x QF = 0 := by
      rw [← hQx, ← hQF, Polynomial.coe_mapRingHom, Polynomial.eval_map, ← Polynomial.aeval_def]
    rw [hq] at h1
    simp only [map_mul, map_pow, Polynomial.aeval_X, map_zero, sub_zero] at h1
    have h2 : Polynomial.aeval x q = 0 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hx)
    have h3 := congrArg (Polynomial.aeval x) (Polynomial.divX_mul_X_add q)
    simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, h2] at h3
    linear_combination h3

theorem exists_mvPolynomial_inverse_coordinate_on_finite {H : Type*} [Field H] (F : Subfield H) {Y : Type*} [Fintype Y] {n : ℕ}
    (p : Y → Fin n → H)
    (hint : ∀ k, ∃ P : Polynomial H, P.Monic ∧ (∀ i, P.coeff i ∈ F) ∧ ∀ y, P.eval (p y k) = 0)
    (k0 : Fin n) (hne : ∀ y, p y k0 ≠ 0) :
    ∃ h : MvPolynomial (Fin n) H, (∀ m, h.coeff m ∈ F) ∧
      ∀ y, MvPolynomial.eval (p y) h * p y k0 = 1 := by
  obtain ⟨P, hPm, hPF, hP0⟩ := hint k0
  obtain ⟨R, a, ha, hR⟩ := exists_aeval_mul_eq_neg_algebraMap_of_root F P hPm.ne_zero hPF
  refine ⟨MvPolynomial.map (algebraMap F H)
      (MvPolynomial.C (-a⁻¹) * Polynomial.aeval (MvPolynomial.X k0) R), ?_, ?_⟩
  · intro m
    rw [MvPolynomial.coeff_map]
    exact SetLike.coe_mem _
  · intro y
    have ha' : algebraMap F H a ≠ 0 := (map_ne_zero_iff _ (algebraMap F H).injective).mpr ha
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, map_mul, MvPolynomial.aeval_C,
      ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, mul_assoc, hR _ (hne y) (hP0 y),
      map_neg, map_inv₀]
    field_simp

end
