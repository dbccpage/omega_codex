import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.RestrictionSplitting.SeriesDecomposition

namespace AbsoluteGrothendieck.W71.Ti
open MvPowerSeries
noncomputable section

variable {K : Type*} [Field K] {d : ℕ}

theorem subst_decomp {ξ : Fin d → PowerSeries K} (hξ : HasSubst ξ) (F : MvPowerSeries (Fin d) K) :
    subst ξ F = PowerSeries.C (constantCoeff F) + ∑ i, ξ i * subst ξ (firstVariableQuotient F i) := by
  conv_lhs => rw [eq_C_add_sum_X_mul_firstVariableQuotient F]
  rw [← coe_substAlgHom hξ, map_add, map_sum, coe_substAlgHom, subst_C]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [← coe_substAlgHom hξ, map_mul, coe_substAlgHom, subst_X hξ]

theorem constantCoeff_subst_curve {ξ : Fin d → PowerSeries K} (hξ : HasSubst ξ)
    (hξ0 : ∀ i, PowerSeries.constantCoeff (ξ i) = 0) (F : MvPowerSeries (Fin d) K) :
    PowerSeries.constantCoeff (subst ξ F) = constantCoeff F := by
  rw [subst_decomp hξ, map_add, map_sum]
  simp [hξ0]

theorem constantCoeff_firstVariableQuotient (F : MvPowerSeries (Fin d) K) (i : Fin d) :
    constantCoeff (firstVariableQuotient F i) = coeff (Finsupp.single i 1) F := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_firstVariableQuotient, if_pos (fun j _ => Finsupp.zero_apply), zero_add]

theorem X_pow_dvd_subst_sub_subst {ξ ξ' : Fin d → PowerSeries K} (hξ0 : ∀ i, PowerSeries.constantCoeff (ξ i) = 0)
    (hξ0' : ∀ i, PowerSeries.constantCoeff (ξ' i) = 0) {k : ℕ}
    (hk : ∀ i, (PowerSeries.X : PowerSeries K) ^ k ∣ ξ i - ξ' i) :
    ∀ F : MvPowerSeries (Fin d) K, (PowerSeries.X : PowerSeries K) ^ k ∣ subst ξ F - subst ξ' F := by
  have hξ : HasSubst ξ := hasSubst_of_constantCoeff_zero hξ0
  have hξ' : HasSubst ξ' := hasSubst_of_constantCoeff_zero hξ0'
  have key : ∀ j, j ≤ k → ∀ F : MvPowerSeries (Fin d) K,
      (PowerSeries.X : PowerSeries K) ^ j ∣ subst ξ F - subst ξ' F := by
    intro j
    induction j with
    | zero => intro _ F; simp
    | succ j ih =>
      intro hj F
      rw [subst_decomp hξ, subst_decomp hξ', add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun i _ => ?_
      have e : ξ i * subst ξ (firstVariableQuotient F i) - ξ' i * subst ξ' (firstVariableQuotient F i) =
          (ξ i - ξ' i) * subst ξ (firstVariableQuotient F i) + ξ' i * (subst ξ (firstVariableQuotient F i) - subst ξ' (firstVariableQuotient F i)) := by
        ring
      rw [e]
      refine dvd_add (dvd_mul_of_dvd_left ((pow_dvd_pow _ hj).trans (hk i)) _) ?_
      rw [pow_succ']
      exact mul_dvd_mul (PowerSeries.X_dvd_iff.2 (hξ0' i)) (ih (by omega) _)
  exact key k le_rfl

theorem X_pow_succ_dvd_subst_sub_linear_part {ξ ξ' : Fin d → PowerSeries K} (hξ0 : ∀ i, PowerSeries.constantCoeff (ξ i) = 0)
    (hξ0' : ∀ i, PowerSeries.constantCoeff (ξ' i) = 0) {k : ℕ}
    (hk : ∀ i, (PowerSeries.X : PowerSeries K) ^ k ∣ ξ i - ξ' i) (F : MvPowerSeries (Fin d) K) :
    (PowerSeries.X : PowerSeries K) ^ (k + 1) ∣ subst ξ F - subst ξ' F -
      ∑ i, PowerSeries.C (coeff (Finsupp.single i 1) F) * (ξ i - ξ' i) := by
  have hξ : HasSubst ξ := hasSubst_of_constantCoeff_zero hξ0
  have hξ' : HasSubst ξ' := hasSubst_of_constantCoeff_zero hξ0'
  rw [subst_decomp hξ, subst_decomp hξ', add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  have e : ξ i * subst ξ (firstVariableQuotient F i) - ξ' i * subst ξ' (firstVariableQuotient F i) -
      PowerSeries.C (coeff (Finsupp.single i 1) F) * (ξ i - ξ' i) =
      (ξ i - ξ' i) * (subst ξ (firstVariableQuotient F i) - PowerSeries.C (coeff (Finsupp.single i 1) F)) +
        ξ' i * (subst ξ (firstVariableQuotient F i) - subst ξ' (firstVariableQuotient F i)) := by
    ring
  rw [e]
  refine dvd_add ?_ ?_
  · rw [pow_succ]
    refine mul_dvd_mul (hk i) (PowerSeries.X_dvd_iff.2 ?_)
    rw [map_sub, constantCoeff_subst_curve hξ hξ0, constantCoeff_firstVariableQuotient, PowerSeries.constantCoeff_C, sub_self]
  · rw [pow_succ']
    exact mul_dvd_mul (PowerSeries.X_dvd_iff.2 (hξ0' i)) (X_pow_dvd_subst_sub_subst hξ0 hξ0' hk _)

theorem curve_eq_of_subst_coordinates_eq (φ : Fin d → MvPowerSeries (Fin d) K)
    (hJ : IsUnit (Matrix.of fun m i : Fin d => coeff (Finsupp.single i 1) (φ m)).det)
    {ξ ξ' : Fin d → PowerSeries K} (hξ0 : ∀ i, PowerSeries.constantCoeff (ξ i) = 0)
    (hξ0' : ∀ i, PowerSeries.constantCoeff (ξ' i) = 0) (he : ∀ m, subst ξ (φ m) = subst ξ' (φ m)) :
    ξ = ξ' := by
  set J := Matrix.of fun m i : Fin d => coeff (Finsupp.single i 1) (φ m) with hJdef
  have hinv : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hJ
  have hM : (J⁻¹).map PowerSeries.C * J.map PowerSeries.C = 1 := by
    rw [← Matrix.map_mul, hinv]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have key : ∀ k : ℕ, ∀ i, (PowerSeries.X : PowerSeries K) ^ (k + 1) ∣ ξ i - ξ' i := by
    intro k
    induction k with
    | zero => intro i; rw [zero_add, pow_one, PowerSeries.X_dvd_iff, map_sub, hξ0, hξ0', sub_self]
    | succ k ih =>
      intro i
      have hw : ∀ m, (PowerSeries.X : PowerSeries K) ^ (k + 1 + 1) ∣ (J.map PowerSeries.C).mulVec (ξ - ξ') m := by
        intro m
        have h := X_pow_succ_dvd_subst_sub_linear_part hξ0 hξ0' ih (φ m)
        rw [he m, sub_self, zero_sub, dvd_neg] at h
        simpa [Matrix.mulVec, dotProduct, hJdef] using h
      have hd : ξ - ξ' = ((J⁻¹).map PowerSeries.C).mulVec ((J.map PowerSeries.C).mulVec (ξ - ξ')) := by
        rw [Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]
      have := congrFun hd i
      rw [Pi.sub_apply] at this
      rw [this, Matrix.mulVec, dotProduct]
      exact Finset.dvd_sum fun m _ => dvd_mul_of_dvd_right (hw m) _
  funext i
  refine sub_eq_zero.1 (PowerSeries.ext fun m => ?_)
  rw [map_zero]
  exact (PowerSeries.X_pow_dvd_iff.1 (key m i)) m (Nat.lt_succ_self m)

end
end AbsoluteGrothendieck.W71.Ti
