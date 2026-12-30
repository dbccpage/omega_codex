import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Operator.DefectCommutesDensity

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

theorem op_c0_single (b : Fin R × ℕ) (x : ℂ_[p]) :
    tendstoZeroCofinite p (Pi.single b x : Fin R × ℕ → ℂ_[p]) :=
  op_c0_fin {b} (Set.finite_singleton b) fun b' hb' =>
    by simp only [Pi.single_apply, if_neg (Set.mem_singleton_iff.not.1 hb')]

theorem op_C_cancel {c : ℂ_[p]} (hc : c ≠ 0) {f : (rankOneBaseCp p).PS}
    (h : MvPowerSeries.C c * f = 0) : f = 0 := by
  have : MvPowerSeries.C c⁻¹ * (MvPowerSeries.C c * f) = f := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  rw [← this, h, mul_zero]

section Main

variable (hp3 : 3 ≤ p) {c : ℂ_[p]} (hc0 : 0 < ‖c‖) (hc1 : ‖c‖ < 1)
    (hD : isCoeffIsometryAt p R c) (hOn : isCoeffSurjectiveAt p R c) {Csd : ℝ} (hCsd0 : 0 ≤ Csd)
    (hS : logEulerDerivBoundedBy p hp3 ‖c‖ Csd) [Nonempty (Fin R × ℕ)] (hL : leibnizRuleCoord)
    {H : Subgroup (padicInertiaSubgroup p)} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)}
    {V : baseGaloisGroup p → Fin R × ℕ → Fin R × ℕ → ℂ_[p]} {Th : Fin R × ℕ → Fin R × ℕ → ℂ_[p]}
    (hTh : isNullColMatrix Th) (hDer : isSenDerivMatrix p H V Th)
    (hDD : ∀ v w, tendstoZeroCofinite p v → tendstoZeroCofinite p w →
      (hasSenDerivative₂ p hp3 ‖c‖ H U (seqToPowerSeries p c v) (seqToPowerSeries p c w) ↔ hasSenDerivAt p H V v w))
include hc0 hc1 hD hOn hCsd0 hS hL hTh hDer hDD

theorem senOperatorDefect_e (j : Fin R) (k : ℕ) :
    senOperatorDefect p hp3 c Th (Pi.single (j, k) 1) = 0 := by
  have hcne : c ≠ 0 := norm_pos_iff.1 hc0
  induction k with
  | zero => exact senOperatorDefect_e0 hp3 c Th j
  | succ k ih =>
    have hvv : seqToPowerSeries p c (c • Pi.single (j, k + 1) 1) =
        fun i => multFormalGroupCoord p * seqToPowerSeries p c (Pi.single (j, k) 1) i := by
      funext i
      rw [seqToPowerSeries_smul_apply, seqToPowerSeries_single, seqToPowerSeries_single]
      by_cases hij : i = j
      · subst hij
        rw [Pi.single_eq_same, Pi.single_eq_same, op_C_mono, op_X_mono]
        congr 1
        rw [pow_succ]
        field_simp
      · rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij, mul_zero, mul_zero]
    have h := op_PhiX hp3 hc0 hc1 hD hOn hCsd0 hS hL hTh hDer hDD
      (op_c0_single (j, k) 1) (op_c0_smul c (op_c0_single (j, k + 1) 1)) hvv
    rw [ih, senOperatorDefect_smul] at h
    funext i
    have hi := congrFun h i
    simp only [Pi.zero_apply, mul_zero] at hi
    exact op_C_cancel hcne hi

theorem senOperatorDefect_fin (v : Fin R × ℕ → ℂ_[p]) (s : Finset (Fin R × ℕ))
    (hs : ∀ b ∉ s, v b = 0) : senOperatorDefect p hp3 c Th v = 0 := by
  have hv : v = ∑ b ∈ s, v b • Pi.single b 1 := by
    funext x
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hx
    · rfl
    · exact hs x hx
  rw [hv, senOperatorDefect_sum hp3 c hTh _ fun b _ => op_c0_smul _ (op_c0_single b 1)]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [senOperatorDefect_smul]
  obtain ⟨j, k⟩ := b
  rw [senOperatorDefect_e hp3 hc0 hc1 hD hOn hCsd0 hS hL hTh hDer hDD j k]
  funext i
  simp

theorem senOperatorDefect_all (v : Fin R × ℕ → ℂ_[p]) (hv : tendstoZeroCofinite p v) :
    senOperatorDefect p hp3 c Th v = 0 := by
  set K := matrixSupNorm Th + Csd + matrixSupNorm Th with hK
  have hK0 : 0 ≤ K := by have := matrixSupNorm_nonneg Th; rw [hK]; linarith
  refine op_zero_of_small hc0 (senOperatorDefect_mem_bd hp3 hD hCsd0 hS hTh hv).1 fun ε hε => ?_
  have hδ : 0 < ε / (K + 1) := div_pos hε (by linarith)
  have hF : {b | ¬ ‖v b‖ < ε / (K + 1)}.Finite := by
    have := eventually_cofinite.1 (Metric.tendsto_nhds.1 hv _ hδ)
    simpa only [dist_zero_right] using this
  classical
  set vF : Fin R × ℕ → ℂ_[p] := fun b => if b ∈ hF.toFinset then v b else 0 with hvF
  have hvF0 : tendstoZeroCofinite p vF :=
    op_c0_fin _ hF.toFinset.finite_toSet fun b hb => by
      rw [hvF]; simp only; rw [if_neg (by simpa using hb)]
  have hPF : senOperatorDefect p hp3 c Th vF = 0 :=
    senOperatorDefect_fin hp3 hc0 hc1 hD hOn hCsd0 hS hL hTh hDer hDD vF hF.toFinset fun b hb => by
      rw [hvF]; simp only; rw [if_neg hb]
  have hsub := senOperatorDefect_sub hp3 c hTh hv hvF0
  rw [hPF, sub_zero] at hsub
  rw [← hsub]
  have hd := op_c0_sub hv hvF0
  have hsmall : vectorSupNorm p (v - vF) ≤ ε / (K + 1) := by
    refine op_vnorm_le hδ.le fun b => ?_
    rw [Pi.sub_apply, hvF]
    simp only
    split_ifs with hb
    · rw [sub_self, norm_zero]; exact hδ.le
    · rw [sub_zero]
      have : b ∉ {b | ¬ ‖v b‖ < ε / (K + 1)} := by simpa using hb
      simp only [Set.mem_ofPred_eq, not_not] at this
      exact this.le
  have hKd : K * (ε / (K + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  exact ((senOperatorDefect_mem_bd hp3 hD hCsd0 hS hTh hd).2.trans
    (mul_le_mul_of_nonneg_left hsmall hK0)).trans hKd

end Main

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
