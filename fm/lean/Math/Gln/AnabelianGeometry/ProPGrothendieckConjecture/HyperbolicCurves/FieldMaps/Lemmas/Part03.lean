import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.CommonKernel

namespace ProPGrothendieck.HyperbolicCurves
theorem fs_holds : ProjectivelyMultiplicativeMap := by
  intro k F G _ _ _ _ _ _ _ φ h1 h2 h3
  have c0 : ∀ b, φ (algebraMap k F b) = algebraMap k G b := fun b => by simpa using h1 0 0 b
  have z0 : φ 0 = 0 := by simpa using c0 0
  have sm : ∀ (a : k) x, φ (a • x) = a • φ x := fun a x => by simpa using h1 x a 0
  have p1 : ∀ x, φ (x + 1) = φ x + 1 := fun x => by simpa using h1 x 1 1
  have nz : ∀ x, φ x = 0 → x = 0 := fun x h => by
    obtain ⟨b, rfl⟩ := h2 x ⟨0, by simp [h]⟩
    rw [c0] at h
    simpa using h
  have dv : ∀ x y, y ≠ 0 → ∃ c : k, φ y * φ (x / y) = c • φ x := fun x y h => by
    obtain ⟨c, e⟩ := h3 y (x / y)
    rw [mul_div_cancel₀ _ h] at e
    exact ⟨(c⁻¹ : kˣ), by rw [e]; exact (inv_smul_smul c _).symm⟩
  have inj : ∀ x y, φ x = φ y → x = y := fun x y h => by
    by_cases y0 : y = 0
    · rw [y0, nz x (by rw [h, y0, z0])]
    have v0 : φ y ≠ 0 := mt (nz y) y0
    obtain ⟨c, e⟩ := dv x y y0
    obtain ⟨b, e'⟩ := h2 (x / y) ⟨c, mul_left_cancel₀ v0 (by rw [e, h, Algebra.smul_def, mul_comm])⟩
    have e2 : x = b • y := by rw [Algebra.smul_def, e', div_mul_cancel₀ _ y0]
    rw [e2, sm, Algebra.smul_def, mul_eq_right₀ v0, map_eq_one_iff _ (algebraMap k G).injective] at h
    rw [e2, h, one_smul]
  have sp : ∀ x y, ∃ a b : k, φ (x + y) = a • φ x + b • φ y := fun x y => by
    by_cases y0 : y = 0
    · exact ⟨1, 0, by simp [y0]⟩
    obtain ⟨c, e⟩ := dv x y y0
    obtain ⟨d, e'⟩ := h3 y (x / y + 1)
    rw [mul_add, mul_div_cancel₀ _ y0, mul_one, p1, mul_add, e, mul_one] at e'
    exact ⟨d * c, d, by rw [e', smul_add, mul_smul]; rfl⟩
  have d1 : ∀ x y (a b c : k), a • φ x + b • φ y = algebraMap k G c → a ≠ 0 → φ (x + y) = φ x + φ y := fun x y a b c e a0 => by
    have e1 : φ x = (-(a⁻¹ * b)) • φ y + algebraMap k G (a⁻¹ * c) := by
      rw [map_mul, ← e, ← Algebra.smul_def, smul_add, smul_smul, inv_mul_cancel₀ a0, smul_smul]
      module
    have e2 := inj _ _ (e1.trans (h1 _ _ _).symm)
    have e3 : x + y = (-(a⁻¹ * b) + 1) • y + algebraMap k F (a⁻¹ * c) := by rw [e2]; module
    rw [e3, h1, e1]
    module
  have d2 : ∀ x y (a b : k), φ (x + y) = a • φ x + b • φ y → a ≠ 1 → φ (x + y) = φ x + φ y := fun x y a b e a1 => by
    obtain ⟨a', b', e'⟩ := sp (x + 1) y
    rw [add_right_comm, p1, p1, e] at e'
    have e1 : (a - a') • φ x + (b - b') • φ y = algebraMap k G (a' - 1) := by
      simp only [Algebra.smul_def, map_sub, map_one] at e' ⊢
      linear_combination e'
    by_cases q1 : a - a' = 0
    · by_cases q2 : b - b' = 0
      · rw [q1, q2, zero_smul, zero_smul, add_zero, eq_comm, map_eq_zero, sub_eq_zero] at e1
        exact absurd ((sub_eq_zero.1 q1).trans e1) a1
      · rw [add_comm, add_comm (φ x)]
        exact d1 y x _ _ _ ((add_comm _ _).trans e1) q2
    · exact d1 x y _ _ _ e1 q1
  have ad : ∀ x y, φ (x + y) = φ x + φ y := fun x y => by
    obtain ⟨a, b, e⟩ := sp x y
    by_cases a1 : a = 1
    · by_cases b1 : b = 1
      · rw [e, a1, b1, one_smul, one_smul]
      · rw [add_comm, add_comm (φ x)]
        exact d2 y x b a (by rw [add_comm, e, add_comm]) b1
    · exact d2 x y a b e a1
  refine fun x y => ⟨ad x y, ?_⟩
  by_cases u0 : φ x = 0
  · rw [u0, nz x u0, zero_mul, zero_mul, z0]
  obtain ⟨c, e⟩ := h3 x y
  obtain ⟨d, e'⟩ := h3 x (y + 1)
  rw [mul_add, mul_one, ad, p1, e, Units.smul_def, Units.smul_def, Algebra.smul_def, Algebra.smul_def] at e'
  have e1 : algebraMap k G (c - d) * φ y = algebraMap k G (d - 1) := mul_left_cancel₀ u0 (by rw [map_sub, map_sub, map_one]; linear_combination e')
  by_cases q : (c : k) - d = 0
  · rw [q, map_zero, zero_mul, eq_comm, map_eq_zero, sub_eq_zero] at e1
    rw [e, Units.smul_def, sub_eq_zero.1 q, e1, one_smul]
  · obtain ⟨b, rfl⟩ := h2 y ⟨(d - 1) / (c - d), by rw [map_div₀, ← e1, mul_div_cancel_left₀ _ ((map_ne_zero _).2 q)]⟩
    rw [c0, mul_comm, mul_comm (φ x), ← Algebra.smul_def, ← Algebra.smul_def, sm]
end ProPGrothendieck.HyperbolicCurves
