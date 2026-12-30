import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulPlane.GradedKernel

namespace AbsoluteGrothendieck.OpenSubgroupModule.Kos2
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf MvPowerSeries
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] {w : Fin 2 → ℤ}

theorem k2_dec (f : PS 1 CC) (hf : constantCoeff f = 0) : ∃ a b : PS 1 CC, f = a * X 0 + b * X 1 := by
  let f0 : PS 1 CC := fun I => if I 0 = 0 then 0 else coeff I f
  have h0 : ∀ I, coeff I f0 = if I 0 = 0 then 0 else coeff I f := fun _ => rfl
  obtain ⟨a, ha⟩ : (X 0 : PS 1 CC) ∣ f0 := X_dvd_iff.mpr fun I hI => by rw [h0, if_pos hI]
  obtain ⟨b, hb⟩ : (X 1 : PS 1 CC) ∣ f - f0 := X_dvd_iff.mpr fun I hI => by
    rw [map_sub, h0]
    split_ifs with e
    · have : I = 0 := by
        ext i
        fin_cases i
        · exact e
        · exact hI
      rw [this, coeff_zero_eq_constantCoeff_apply, hf, sub_zero]
    · exact sub_self _
  exact ⟨a, b, by linear_combination ha + hb⟩

theorem coeff_add_single_mul_X {m : ℕ} (a : PS m CC) (i : Fin (m + 1)) (I : Fin (m + 1) →₀ ℕ) :
    coeff (I + Finsupp.single i 1) (a * X i) = coeff I a := by
  rw [X, coeff_add_mul_monomial, mul_one]

theorem coeff_mul_X_eq_zero {m : ℕ} (a : PS m CC) (i : Fin (m + 1)) (I : Fin (m + 1) →₀ ℕ) (hI : I i = 0) :
    coeff I (a * X i) = 0 := X_dvd_iff.mp (Dvd.intro_left a rfl) I hI

theorem koszul_syzygy_two_variables (a b : PS 1 CC) (h : a * X 0 + b * X 1 = 0) : ∃ t, a = t * X 1 ∧ b = -(t * X 0) := by
  obtain ⟨t, ht⟩ : (X 1 : PS 1 CC) ∣ a := X_dvd_iff.mpr fun I hI => by
    have := congrArg (coeff (I + Finsupp.single 0 1)) h
    rwa [map_add, coeff_add_single_mul_X, coeff_mul_X_eq_zero b 1 _ (by simp [hI]), add_zero, map_zero] at this
  refine ⟨t, by rw [ht]; ring, ?_⟩
  have hX : (X 1 : PS 1 CC) ≠ 0 := fun e => by
    have := congrArg (coeff (Finsupp.single 1 1)) e
    simp [coeff_X] at this
  exact mul_right_cancel₀ hX (by rw [ht] at h; linear_combination h)

theorem k2_lin (a b : PS 1 CC) :
    coeff (Finsupp.single 0 1) (a * X 0 + b * X 1) = constantCoeff a ∧
    coeff (Finsupp.single 1 1) (a * X 0 + b * X 1) = constantCoeff b := by
  have h0 := coeff_add_single_mul_X a 0 0
  have h1 := coeff_add_single_mul_X b 1 0
  rw [zero_add, coeff_zero_eq_constantCoeff_apply] at h0 h1
  rw [map_add, map_add, h0, h1, coeff_mul_X_eq_zero b 1 _ (by simp), coeff_mul_X_eq_zero a 0 _ (by simp)]
  simp

theorem k2_pair (l0 l1 : PS 1 CC) (c0 : constantCoeff l0 = 0) (c1 : constantCoeff l1 = 0)
    (h00 : coeff (Finsupp.single 0 1) l0 ≠ 0) (h01 : coeff (Finsupp.single 1 1) l0 = 0)
    (h11 : coeff (Finsupp.single 1 1) l1 ≠ 0) :
    (∀ f : PS 1 CC, constantCoeff f = 0 → ∃ x y, f = x * l0 + y * l1) ∧
    ∀ x y, x * l0 + y * l1 = 0 → ∃ t, x = t * l1 ∧ y = -(t * l0) := by
  obtain ⟨a, b, rfl⟩ := k2_dec l0 c0
  obtain ⟨c, d, rfl⟩ := k2_dec l1 c1
  rw [(k2_lin _ _).1] at h00
  rw [(k2_lin _ _).2] at h01 h11
  have hu : IsUnit (a * d - b * c) := isUnit_iff_constantCoeff.mpr (by
    rw [map_sub, map_mul, map_mul, h01, zero_mul, sub_zero]
    exact (mul_ne_zero h00 h11).isUnit)
  obtain ⟨e, he⟩ := hu.exists_left_inv
  constructor
  · intro f hf
    obtain ⟨x, y, rfl⟩ := k2_dec f hf
    exact ⟨e * (x * d - y * c), e * (y * a - x * b), by linear_combination (-(x * X 0 + y * X 1)) * he⟩
  · intro x y h
    obtain ⟨t, h1, h2⟩ := koszul_syzygy_two_variables (x * a + y * c) (x * b + y * d) (by linear_combination h)
    exact ⟨e * t, by linear_combination (-x) * he + e * d * h1 - e * c * h2,
      by linear_combination (-y) * he + e * a * h2 - e * b * h1⟩

theorem exists_gradedKernelBasis_of_maximalIdeal [CharZero CC] (hw : w 0 ≠ w 1) {ι : Type} [Fintype ι] [DecidableEq ι] (wa : ι → ℤ)
    (lam : ι → PS 1 CC) (k : ℤ) (hl : ∀ a, isWeightHomogeneous w (lam a) (wa a + k)) (hc : ∀ a, constantCoeff (lam a) = 0)
    (h0 : ∃ a, coeff (Finsupp.single 0 1) (lam a) ≠ 0) (h1 : ∃ a, coeff (Finsupp.single 1 1) (lam a) ≠ 0) :
    ∃ a0 a1 : ι, a0 ≠ a1 ∧ wa a0 + k = w 0 ∧ wa a1 + k = w 1 ∧
      ∃ B : Option {a // a ≠ a0 ∧ a ≠ a1} → ι → PS 1 CC,
      isGradedKernelBasis w wa lam (fun j => j.elim (wa a0 + wa a1 + k) fun i => wa i) B ∧
      ∀ (t : Option {a // a ≠ a0 ∧ a ≠ a1} → PS 1 CC) (j : {a // a ≠ a0 ∧ a ≠ a1}),
        ∑ i, t i * B i j = t (some j) := by
  obtain ⟨a0, h0⟩ := h0
  obtain ⟨a1, h1⟩ := h1
  have e0 := (weight_eq_of_isWeightHomogeneous (hl a0) h0).symm
  have e1 := (weight_eq_of_isWeightHomogeneous (hl a1) h1).symm
  rw [k2_wt_single] at e0 e1
  have hne : a0 ≠ a1 := fun e => hw (by rw [← e0, ← e1, e])
  obtain ⟨p1, p2⟩ := k2_pair (lam a0) (lam a1) (hc a0) (hc a1) h0
    (isWeightHomogeneous_iff_coeff.mp (hl a0) _ (by rw [k2_wt_single, e0]; exact hw.symm)) h1
  exact ⟨a0, a1, hne, e0, e1, exists_gradedKernelBasis_of_regular_pair wa lam k a0 a1 hne hl (fun e => h1 (by rw [e, map_zero]))
    (fun a => p1 _ (hc a)) p2⟩

end
end AbsoluteGrothendieck.OpenSubgroupModule.Kos2
