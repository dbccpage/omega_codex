import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Cocycle.LowCoefficients

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

section Gen

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem norm_pow_sub_one_le_of_norm_eq_one {t : K} (ht : ‖t‖ = 1) (k : ℕ) : ‖t ^ k - 1‖ ≤ ‖t - 1‖ := by
  rw [← geom_sum_mul, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_pow, ht, one_pow]

theorem norm_cocycleActionMatrix_sub_identity_le [MulSemiringAction (baseGaloisGroup p) K] (ι : ℤ_[p] →+* K)
    (hι : ∀ x, ‖ι x‖ ≤ ‖x‖) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (v : K)
    (hv0 : 0 < ‖v‖) (hv1 : ‖v‖ < 1) (σ : baseGaloisGroup p) (hsv : ‖σ • v‖ = ‖v‖) {L : ℕ} (hL : 1 ≤ L)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hvL : ‖v‖ ^ L ≤ η) (ht : ‖σ • v - v‖ ≤ η * ‖v‖)
    (hU : ∀ i j, lowCoeffsNearConst L η (if i = j then 1 else 0) (U σ i j))
    (hQ : lowCoeffsNearConst L η 1 (binomialSubOneDivX (cyclotomicCharValue p σ))) (a b : Fin R × ℕ) :
    ‖cocycleActionMatrix ι U v σ a b - infiniteIdentityMatrix a b‖ ≤ η := by
  classical
  obtain ⟨i, l⟩ := a
  obtain ⟨j, k⟩ := b
  have hvne : v ≠ 0 := norm_pos_iff.1 hv0
  have hsvne : σ • v ≠ 0 := by
    intro h; rw [h, norm_zero] at hsv; linarith
  have hιA : ∀ x : ℤ_[p], ‖ι x‖ ≤ 1 := fun x => (hι x).trans (PadicInt.norm_le_one x)
  rw [cocycleActionMatrix_apply]
  simp only
  rcases lt_or_ge l k with hlk | hlk
  · rw [cocycleMatrixPadicCoeff_lt U σ i j hlk, map_zero, mul_zero, zero_sub, norm_neg]
    have : infiniteIdentityMatrix (i, l) (j, k) = (0 : K) := by
      unfold infiniteIdentityMatrix
      rw [if_neg]
      intro h
      have := congrArg Prod.snd h
      simp only at this
      omega
    rw [this, norm_zero]
    exact hη0
  obtain ⟨d, rfl⟩ : ∃ d, l = k + d := ⟨l - k, by omega⟩
  set t := v / (σ • v) with htdef
  have htn : ‖t‖ = 1 := by rw [htdef, norm_div, hsv, div_self hv0.ne']
  have ht1 : ‖t - 1‖ ≤ η := by
    have e : t - 1 = (v - σ • v) / (σ • v) := by
      rw [htdef, div_sub_one hsvne]
    rw [e, norm_div, hsv, norm_sub_rev, div_le_iff₀ hv0]
    exact ht
  have hM : v ^ (k + d) * ((σ • v) ^ k)⁻¹ = t ^ k * v ^ d := by
    rw [htdef, div_pow, pow_add]
    field_simp
  rw [hM]
  have hone : infiniteIdentityMatrix (i, k + d) (j, k) = ι (if i = j ∧ d = 0 then 1 else 0) := by
    unfold infiniteIdentityMatrix
    by_cases hij : i = j <;> by_cases hd : d = 0 <;> simp [hij, hd]
  rw [hone]
  set A := cocycleMatrixPadicCoeff U σ i j (k + d) k with hA
  set δ : ℤ_[p] := if i = j ∧ d = 0 then 1 else 0 with hδ
  have hvd1 : ‖v ^ d‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hv1.le
  rcases lt_or_ge d L with hdL | hdL
  · have hAd : ‖A - δ‖ ≤ η := norm_cocycleMatrixPadicCoeff_sub_le hη0 hη1 hU hQ i j k d hdL
    have e : t ^ k * v ^ d * ι A - ι δ = (t ^ k - 1) * (v ^ d * ι A) + v ^ d * ι (A - δ) := by
      by_cases hd : d = 0
      · subst hd
        rw [map_sub, pow_zero]; ring
      · have : δ = 0 := by rw [hδ]; simp [hd]
        rw [this, map_sub, map_zero]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans
        ((norm_pow_sub_one_le_of_norm_eq_one htn k).trans ht1)
      rw [norm_mul]
      exact mul_le_one₀ hvd1 (norm_nonneg _) (hιA A)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hvd1).trans ((hι _).trans hAd)
  · have : δ = 0 := by rw [hδ]; simp [show d ≠ 0 by omega]
    rw [this, map_zero, sub_zero, norm_mul, norm_mul, norm_pow, htn, one_pow, one_mul]
    have hvd : ‖v ^ d‖ ≤ ‖v‖ ^ L := by
      rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg _) hv1.le hdL
    exact (mul_le_of_le_one_right (norm_nonneg _) (hιA A)).trans (hvd.trans hvL)

end Gen

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
