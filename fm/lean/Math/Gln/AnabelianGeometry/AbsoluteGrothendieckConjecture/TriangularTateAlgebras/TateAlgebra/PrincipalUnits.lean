import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.TateAlgebra.GaussNormMultiplicative

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {σ : Type}

theorem tateAlgebra_norm_eq_unitGaussNorm (f : TA K σ) : ‖f‖ = gn f.val := rfl

theorem tateAlgebra_normMulClass [Fintype σ] : NormMulClass (TA K σ) :=
  ⟨fun a b => by
    rw [tateAlgebra_norm_eq_unitGaussNorm, tateAlgebra_norm_eq_unitGaussNorm, tateAlgebra_norm_eq_unitGaussNorm, AbsoluteGrothendieck.SenFunctionGaussPoints.U.polyradiusTateAlgebra₂.val_mul]
    exact unitGaussNorm_mul a.restricted b.restricted⟩

theorem exists_restricted_inv_of_unitGaussNorm_sub_one_lt [CompleteSpace K] {u : MvPowerSeries σ K} (hu : IsInUnitTateAlgebra u) (h1 : gn (u - 1) < 1) :
    ∃ v : MvPowerSeries σ K, IsInUnitTateAlgebra v ∧ u * v = 1 ∧ gn (v - 1) = gn (u - 1) := by
  have hn : ‖(1 : TA K σ) - AbsoluteGrothendieck.SenFunctionGaussPoints.U.polyradiusTateAlgebra₂.mk u hu‖ < 1 := by
    show gn ((1 : MvPowerSeries σ K) - u) < 1
    rw [← neg_sub, unitGaussNorm_neg]
    exact h1
  have hunit : IsUnit (AbsoluteGrothendieck.SenFunctionGaussPoints.U.polyradiusTateAlgebra₂.mk u hu : TA K σ) := by
    have := isUnit_one_sub_of_norm_lt_one hn
    rwa [sub_sub_cancel] at this
  obtain ⟨V, hUV⟩ := hunit.exists_right_inv
  have hUV' : u * V.val = 1 := congrArg AbsoluteGrothendieck.SenFunctionGaussPoints.U.polyradiusTateAlgebra₂.val hUV
  have hR1 : IsInUnitTateAlgebra (1 : MvPowerSeries σ K) := restrictedSeries_one
  have hRu1 : IsInUnitTateAlgebra (u - 1) := restrictedSeries_sub hu hR1
  have hRv1 : IsInUnitTateAlgebra (V.val - 1) := restrictedSeries_sub V.restricted hR1
  have e1 : V.val - 1 = -((u - 1) * V.val) := by rw [sub_mul, hUV', one_mul, neg_sub]
  have e2 : u - 1 = -((V.val - 1) * u) := by rw [sub_mul, one_mul, mul_comm V.val u, hUV', neg_sub]
  have hgu : gn u ≤ 1 := by
    have h := unitGaussNorm_add_le_max hRu1 hR1
    rw [sub_add_cancel, unitGaussNorm_one] at h
    exact h.trans (max_le h1.le le_rfl)
  have hgv : gn V.val ≤ max (gn (V.val - 1)) 1 := by
    have h := unitGaussNorm_add_le_max hRv1 hR1
    rwa [sub_add_cancel, unitGaussNorm_one] at h
  have hb : gn (V.val - 1) ≤ gn (u - 1) * max (gn (V.val - 1)) 1 := by
    calc gn (V.val - 1) = gn ((u - 1) * V.val) := by rw [e1, unitGaussNorm_neg]
      _ ≤ gn (u - 1) * gn V.val := unitGaussNorm_mul_le hRu1 V.restricted
      _ ≤ _ := mul_le_mul_of_nonneg_left hgv (unitGaussNorm_nonneg _)
  have hba : gn (V.val - 1) ≤ gn (u - 1) := by
    rcases le_total (gn (V.val - 1)) 1 with h | h
    · rw [max_eq_right h, mul_one] at hb; exact hb
    · rw [max_eq_left h] at hb
      have hpos : 0 < gn (V.val - 1) := lt_of_lt_of_le one_pos h
      have := mul_lt_mul_of_pos_right h1 hpos
      rw [one_mul] at this
      exact absurd (hb.trans_lt this) (lt_irrefl _)
  have hab : gn (u - 1) ≤ gn (V.val - 1) := by
    calc gn (u - 1) = gn ((V.val - 1) * u) := by rw [e2, unitGaussNorm_neg]
      _ ≤ gn (V.val - 1) * gn u := unitGaussNorm_mul_le hRv1 hu
      _ ≤ gn (V.val - 1) * 1 := mul_le_mul_of_nonneg_left hgu (unitGaussNorm_nonneg _)
      _ = _ := mul_one _
  exact ⟨V.val, V.restricted, hUV', le_antisymm hba hab⟩

end

end AbsoluteGrothendieck.UltrametricPolydiscs
