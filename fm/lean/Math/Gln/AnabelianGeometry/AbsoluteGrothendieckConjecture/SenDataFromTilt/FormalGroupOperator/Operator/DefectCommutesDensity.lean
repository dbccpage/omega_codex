import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Operator.DefectCommutes

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

theorem vectorGaussNorm_sub_le_max {r : ℝ} (hr : 0 ≤ r) (f g : Fin R → (rankOneBaseCp p).PS)
    (hf : ∀ i, f i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) (hg : ∀ i, g i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) :
    vectorGaussNorm r (f - g) ≤ max (vectorGaussNorm r f) (vectorGaussNorm r g) := by
  have hng : ∀ i, (-g) i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r := fun i => Subring.neg_mem _ (hg i)
  have h1 : vectorGaussNorm r (f + -g) ≤ max (vectorGaussNorm r f) (vectorGaussNorm r (-g)) :=
    AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.vectorGaussNorm_add_le_max r hr f (-g) hf hng
  have h2 : vectorGaussNorm r (-g) = vectorGaussNorm r g := AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.vectorGaussNorm_neg r g
  rw [h2, ← sub_eq_add_neg] at h1
  exact h1

theorem op_PhiX (hp3 : 3 ≤ p) {c : ℂ_[p]} (hc0 : 0 < ‖c‖) (hc1 : ‖c‖ < 1)
    (hD : isCoeffIsometryAt p R c) (hOn : isCoeffSurjectiveAt p R c) {Csd : ℝ} (hCsd0 : 0 ≤ Csd)
    (hS : logEulerDerivBoundedBy p hp3 ‖c‖ Csd) [Nonempty (Fin R × ℕ)] (hL : leibnizRuleCoord)
    {H : Subgroup (padicInertiaSubgroup p)} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)}
    {V : baseGaloisGroup p → Fin R × ℕ → Fin R × ℕ → ℂ_[p]} {Th : Fin R × ℕ → Fin R × ℕ → ℂ_[p]}
    (hTh : isNullColMatrix Th) (hDer : isSenDerivMatrix p H V Th)
    (hDD : ∀ v w, tendstoZeroCofinite p v → tendstoZeroCofinite p w →
      (hasSenDerivative₂ p hp3 ‖c‖ H U (seqToPowerSeries p c v) (seqToPowerSeries p c w) ↔ hasSenDerivAt p H V v w))
    {v v' : Fin R × ℕ → ℂ_[p]} (hv : tendstoZeroCofinite p v) (hv' : tendstoZeroCofinite p v')
    (hvv : seqToPowerSeries p c v' = fun i => multFormalGroupCoord p * seqToPowerSeries p c v i) :
    senOperatorDefect p hp3 c Th v' = fun i => multFormalGroupCoord p * senOperatorDefect p hp3 c Th v i := by
  have hρ : (0 : ℝ) ≤ ‖c‖ := norm_nonneg c
  set K := matrixSupNorm Th + Csd + matrixSupNorm Th with hK
  have hK0 : 0 ≤ K := by have := matrixSupNorm_nonneg Th; rw [hK]; linarith
  have hm1 := (senOperatorDefect_mem_bd hp3 hD hCsd0 hS hTh hv').1
  have hm2 := (op_vnorm_X hc0 hc1.le _ (senOperatorDefect_mem_bd hp3 hD hCsd0 hS hTh hv).1).1
  suffices hz : senOperatorDefect p hp3 c Th v' - (fun i => multFormalGroupCoord p * senOperatorDefect p hp3 c Th v i) = 0 by
    exact sub_eq_zero.1 hz
  refine op_zero_of_small hc0 (fun i => Subring.sub_mem _ (hm1 i) (hm2 i)) fun ε hε => ?_
  have hδ : 0 < ε / (K + 1) := div_pos hε (by linarith)
  obtain ⟨k, a, u, hu, hsm⟩ := hDer.2 v hv (ε / (K + 1)) hδ
  have hu' : ∀ l, ∃ u', tendstoZeroCofinite p u' ∧
      seqToPowerSeries p c u' = fun i => multFormalGroupCoord p * seqToPowerSeries p c (u l) i := fun l =>
    hOn _ fun i => Subring.mul_mem _ (op_X_mem _) ((hD (u l) (hu l).1).1 i)
  choose u' hu'0 hu'e using hu'
  have hz0 : tendstoZeroCofinite p (∑ l, a l • u l) :=
    op_c0_sum _ fun l _ => op_c0_smul _ (hu l).1
  have hz'0 : tendstoZeroCofinite p (∑ l, a l • u' l) :=
    op_c0_sum _ fun l _ => op_c0_smul _ (hu'0 l)
  have hPz : senOperatorDefect p hp3 c Th (∑ l, a l • u' l) =
      fun i => multFormalGroupCoord p * senOperatorDefect p hp3 c Th (∑ l, a l • u l) i := by
    rw [senOperatorDefect_sum hp3 c hTh _ fun l _ => op_c0_smul _ (hu'0 l),
      senOperatorDefect_sum hp3 c hTh _ fun l _ => op_c0_smul _ (hu l).1]
    funext i
    rw [Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [senOperatorDefect_smul, senOperatorDefect_smul]
    simp only
    rw [op_PhiX_diff hp3 hc0 hc1 hOn hL hDer hDD (hu l).1 (hu l).2 (hu'0 l) (hu'e l)]
    ring
  have hrel : seqToPowerSeries p c (v' - ∑ l, a l • u' l) =
      fun i => multFormalGroupCoord p * seqToPowerSeries p c (v - ∑ l, a l • u l) i := by
    rw [seqToPowerSeries_map_sub, seqToPowerSeries_map_sub, seqToPowerSeries_sum, seqToPowerSeries_sum, hvv]
    funext i
    simp only [Pi.sub_apply, Finset.sum_apply, seqToPowerSeries_smul_apply, hu'e]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have hd1 : tendstoZeroCofinite p (v' - ∑ l, a l • u' l) := op_c0_sub hv' hz'0
  have hd2 : tendstoZeroCofinite p (v - ∑ l, a l • u l) := op_c0_sub hv hz0
  have heq : senOperatorDefect p hp3 c Th v' - (fun i => multFormalGroupCoord p * senOperatorDefect p hp3 c Th v i) =
      senOperatorDefect p hp3 c Th (v' - ∑ l, a l • u' l) -
        (fun i => multFormalGroupCoord p * senOperatorDefect p hp3 c Th (v - ∑ l, a l • u l) i) := by
    rw [senOperatorDefect_sub hp3 c hTh hv' hz'0, senOperatorDefect_sub hp3 c hTh hv hz0, hPz]
    funext i
    simp only [Pi.sub_apply]
    ring
  rw [heq]
  obtain ⟨hP1m, hP1b⟩ := senOperatorDefect_mem_bd hp3 hD hCsd0 hS hTh hd1
  obtain ⟨hP2m, hP2b⟩ := senOperatorDefect_mem_bd hp3 hD hCsd0 hS hTh hd2
  obtain ⟨hXm, hXb⟩ := op_vnorm_X hc0 hc1.le _ hP2m
  have hV1 : vectorSupNorm p (v' - ∑ l, a l • u' l) ≤ vectorSupNorm p (v - ∑ l, a l • u l) := by
    rw [← (hD _ hd1).2, ← (hD _ hd2).2, hrel]
    exact (op_vnorm_X hc0 hc1.le _ (hD _ hd2).1).2
  have hKd : K * (ε / (K + 1)) ≤ ε := by
    rw [mul_div_assoc']
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  refine (vectorGaussNorm_sub_le_max hρ _ _ hP1m hXm).trans (max_le ?_ ?_)
  · calc _ ≤ K * vectorSupNorm p (v' - ∑ l, a l • u' l) := hP1b
      _ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left (hV1.trans hsm.le) hK0
      _ ≤ ε := hKd
  · calc _ ≤ vectorGaussNorm ‖c‖ (senOperatorDefect p hp3 c Th (v - ∑ l, a l • u l)) := hXb
      _ ≤ K * vectorSupNorm p (v - ∑ l, a l • u l) := hP2b
      _ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left hsm.le hK0
      _ ≤ ε := hKd

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
