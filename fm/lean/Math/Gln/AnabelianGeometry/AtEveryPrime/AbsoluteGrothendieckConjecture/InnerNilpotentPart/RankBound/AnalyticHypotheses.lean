import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.RankBound.AnalyticHypotheses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.IntegralEigenvectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.LeibnizRule
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.RingDerivative

namespace AbsoluteGrothendieck.InnerNilpotentPart.RankLeTwoAtEveryPrime
open AbsoluteGrothendieck.InnerNilpotentPart.RankLeTwo
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.K AbsoluteGrothendieck.MagnusFoxCusps.CuspTorsionRelations MvPowerSeries Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem rk_AE (hp2 : 2 ≤ p) {h : ℕ} {H : Subgroup (padicInertiaSubgroup p)} {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]}
    {U : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) (padicIntMvPowerSeries p h)} (hMod : isSemilinearModuleData p H a U)
    (hc : ∀ σ ∈ H, ∀ i j : Fin h, coeff 0 (U σ i j) = a σ j i) (k : ℕ)
    (Th : Fin h × (Fin h →₀ ℕ) → Fin h × (Fin h →₀ ℕ) → ℂ_[p])
    (hIsMat : isNullColMatrix Th) (hDer : isSenDerivMatrix p H (rescaledActionMatrixAtEveryPrime p hp2 a U k) Th) (v : Fin h → padicIntMvPowerSeries p h)
    (hv : ∀ σ ∈ H, U σ *ᵥ (fun j => galoisSubst p a σ (v j)) = fun i => inertiaCyclotomicCharVal p σ • v i) :
    oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th *ᵥ (fun i => seriesToPadicComplex p (v i)) =
      fun i => logDerivation p (senMatrixConstTerm p Th) (seriesToPadicComplex p (v i)) := by
  have hp3 : 2 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hMod1 := isSemilinearModuleData_rank_one p hMod
  obtain ⟨-, C, hC⟩ := existsBoundedActionDerivative_holds_atEveryPrime p hp3 H a _ hMod1
  obtain ⟨Θ, hΘm, -, hΘd⟩ := hC k
  obtain ⟨ha1, hac⟩ := mod_cong p hMod k
  set Hz := torsionPointFixingSubgroup p H a k ha1 hMod.2.1 with hHzdef
  have hHzH : Hz ≤ H := torsionPointFixingSubgroup_le p H a k ha1 hMod.2.1
  have hHzo : IsOpen (Hz : Set (padicInertiaSubgroup p)) := torsionPointFixingSubgroup_open p hMod.1 k ha1 hMod.2.1 hac
  have hHzF : ∀ σ ∈ Hz, isTrivialModPow p a k σ := torsionPointFixingSubgroup_fixes p H a k ha1 hMod.2.1
  have hT0 : isLevelTorsionPoint p k (0 : Fin h → ℂ_[p]) := fun _ => by simp
  have hDz := (senMatrix_at_torsion_point_atEveryPrime p hp3 H Hz a U k 0 Th hMod hT0 hHzo hHzH hHzF hIsMat hDer).1
  rw [senMatrixAt_zero] at hDz
  have hW : ∀ σ ∈ Hz, ∀ i j, fibreMatrix p U 0 σ i j = (rankOneBaseCp p).ι (a σ j i) := fun σ hσ i j => by
    rw [fibreMatrix, evalPadicIntSeries_zero_eq_coeff_zero, hc σ (hHzH hσ)]
  have hE := ringDerivativeEqLogDerivation_of_leibniz_atEveryPrime p (senOperator_leibniz_atEveryPrime p) hp2 H a hMod1 k Θ hΘm hΘd Hz (fibreMatrix p U 0)
    (senMatrixConstTerm p Th) hHzo hHzH hW hDz
  exact one_sub_senMatrix_eigenvector_of_leibniz_atEveryPrime p hp2 H a U hMod k Th hIsMat hDer (senMatrixConstTerm p Th) (fun f u w hf hu hw hfuw => by
    rw [senOperator_leibniz_atEveryPrime p hp2 H a U hMod k Θ hΘm hΘd Th hIsMat hDer f u w hf hu hw hfuw, hE f hf]) v hv

end

end AbsoluteGrothendieck.InnerNilpotentPart.RankLeTwoAtEveryPrime
