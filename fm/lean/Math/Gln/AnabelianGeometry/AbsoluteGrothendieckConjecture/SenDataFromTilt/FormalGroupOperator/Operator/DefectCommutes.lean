import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Operator.DefectBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Operator.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.ClosedDiscs.ActionIsometry

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

theorem op_gauss_X {r : ℝ} (hr : 0 < r) :
    polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => r) (multFormalGroupCoord p) = r :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_X (C' := ℂ_[p]) (g := 1) (fun _ => hr) 0

theorem op_vnorm_X {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (f : Fin R → (rankOneBaseCp p).PS)
    (hf : ∀ i, f i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) :
    (∀ i, multFormalGroupCoord p * f i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) ∧
      vectorGaussNorm r (fun i => multFormalGroupCoord p * f i) ≤ vectorGaussNorm r f := by
  have hm : ∀ i, multFormalGroupCoord p * f i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r := fun i =>
    Subring.mul_mem _ (op_X_mem r) (hf i)
  refine ⟨hm, ?_⟩
  refine AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.vectorGaussNorm_le_of_forall_le r _ (AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.vectorGaussNorm_nonneg r f) _ fun i => ?_
  have h1 : polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => r) (multFormalGroupCoord p * f i) ≤
      polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => r) (multFormalGroupCoord p) *
        polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => r) (f i) :=
    AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two.discGaussNorm_mul_le r hr0.le _ _ (op_X_mem r) (hf i)
  rw [op_gauss_X hr0] at h1
  have h2 : polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => r) (f i) ≤ vectorGaussNorm r f :=
    AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.polyradiusGaussNorm_le_vectorGaussNorm r f i
  have h3 : 0 ≤ polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => r) (f i) :=
    AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg _ _
  have h4 : r * polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => r) (f i) ≤
      polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => r) (f i) := by nlinarith
  exact (h1.trans h4).trans h2

theorem sF_mul_ds_multFormalGroupCoord_mul (hp3 : 3 ≤ p) (f : (rankOneBaseCp p).PS) :
    (multFormalGroupFunctions p hp3).sF * (multFormalGroupFunctions p hp3).ds (multFormalGroupCoord p * f) =
      (multFormalGroupFunctions p hp3).sF * (multFormalGroupFunctions p hp3).ds (multFormalGroupCoord p) * f +
        multFormalGroupCoord p * ((multFormalGroupFunctions p hp3).sF * (multFormalGroupFunctions p hp3).ds f) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem op_PhiX_diff (hp3 : 3 ≤ p) {c : ℂ_[p]} (hc0 : 0 < ‖c‖) (hc1 : ‖c‖ < 1)
    (hOn : isCoeffSurjectiveAt p R c) (hL : leibnizRuleCoord)
    {H : Subgroup (padicInertiaSubgroup p)} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)}
    {V : baseGaloisGroup p → Fin R × ℕ → Fin R × ℕ → ℂ_[p]} {Th : Fin R × ℕ → Fin R × ℕ → ℂ_[p]}
    (hDer : isSenDerivMatrix p H V Th)
    (hDD : ∀ v w, tendstoZeroCofinite p v → tendstoZeroCofinite p w →
      (hasSenDerivative₂ p hp3 ‖c‖ H U (seqToPowerSeries p c v) (seqToPowerSeries p c w) ↔ hasSenDerivAt p H V v w))
    {v v' : Fin R × ℕ → ℂ_[p]} (hv : tendstoZeroCofinite p v) (hvd : ∃ w, hasSenDerivAt p H V v w)
    (hv' : tendstoZeroCofinite p v') (hvv : seqToPowerSeries p c v' = fun i => multFormalGroupCoord p * seqToPowerSeries p c v i) :
    senOperatorDefect p hp3 c Th v' = fun i => multFormalGroupCoord p * senOperatorDefect p hp3 c Th v i := by
  obtain ⟨w, hw⟩ := hvd
  have hwe : w = infiniteMatrixMulVec p Th v := hDer.1 v w hv hw
  have hd := (hDD v w hv hw.1).2 hw
  have hLd := hL p hp3 ‖c‖ H R U _ _ hc0 hc1 hd
  obtain ⟨w', hw'0, hw'e⟩ := hOn _ hLd.2.1
  rw [← hvv, ← hw'e] at hLd
  have hw'd := (hDD v' w' hv' hw'0).1 hLd
  have hw'a : w' = infiniteMatrixMulVec p Th v' := hDer.1 v' w' hv' hw'd
  unfold senOperatorDefect
  rw [← hw'a, hw'e, hvv, op_mulVec_mul, ← hwe]
  funext i
  simp only [logEulerDerivVec, Pi.sub_apply, Pi.add_apply, sF_mul_ds_multFormalGroupCoord_mul]
  ring

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
