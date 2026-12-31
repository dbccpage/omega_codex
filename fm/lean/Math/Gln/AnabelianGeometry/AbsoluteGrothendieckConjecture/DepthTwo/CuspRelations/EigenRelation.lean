import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.EigenRelationStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.ValueAtZero
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.PolydiscOperator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.TorsionPointStabilizer

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo MvPowerSeries Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem isSemilinearModuleData_rank_one {h R : ℕ} {H : Subgroup (padicInertiaSubgroup p)}
    {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)}
    (hMod : isSemilinearModuleData p H a U) :
    isSemilinearModuleData p H a (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) := by
  refine ⟨hMod.1, hMod.2.1, hMod.2.2.1, ?_, ?_⟩
  · intro σ _ τ _
    have h0 : galoisSubst p a σ 0 = 0 := by rw [galoisSubst_ringHom]; exact map_zero _
    have h1 : galoisSubst p a σ 1 = 1 := by rw [galoisSubst_ringHom]; exact map_one _
    rw [Matrix.map_one _ h0 h1, mul_one]
  · intro k
    exact Filter.Eventually.of_forall fun σ _ i j => by rw [sub_self]; exact zero_mem _

theorem senMatrixAt_zero {h R : ℕ} (c : ℂ_[p])
    (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p]) :
    senMatrixAt p c 0 Th = senMatrixConstTerm p Th := by
  funext i j
  simp [senMatrixAt, ev0_eq, coeff_senMatrixSeries, senMatrixConstTerm]

theorem CuspB_of (hF0 : foxMatrixAtZero p) (hRing : ringDerivativeEqLogDerivation p)
    (hLeib : senOperatorLeibniz p) (hAsm : eigenvectorRelationOfLeibniz p) : eigenvectorLogDerivationEq p := by
  intro H0 V _ _ _ _ _ _ g gen ρ e0 hp2 hHyp H a U hFox k Th hIsMat hDer v hv
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hF0' := hF0 H0 V g gen ρ e0 hp2 hHyp H a U hFox
  obtain ⟨-, -, hMod, -, -⟩ := hFox
  have hMod1 := isSemilinearModuleData_rank_one p hMod
  obtain ⟨-, C, hC⟩ := existsBoundedActionDerivative_holds p hp3 H a _ hMod1
  obtain ⟨Θ, hΘm, -, hΘd⟩ := hC k
  obtain ⟨ha1, hac⟩ := mod_cong p hMod k
  set Hz := torsionPointFixingSubgroup p H a k ha1 hMod.2.1 with hHzdef
  have hHzH : Hz ≤ H := torsionPointFixingSubgroup_le p H a k ha1 hMod.2.1
  have hHzo : IsOpen (Hz : Set (padicInertiaSubgroup p)) := torsionPointFixingSubgroup_open p hMod.1 k ha1 hMod.2.1 hac
  have hHzF : ∀ σ ∈ Hz, isTrivialModPow p a k σ := torsionPointFixingSubgroup_fixes p H a k ha1 hMod.2.1
  have hT0 : isLevelTorsionPoint p k (0 : Fin (g * 2) → ℂ_[p]) := fun _ => by simp
  have hDz := (senMatrix_at_torsion_point p hp3 H Hz a U k 0 Th hMod hT0 hHzo hHzH hHzF hIsMat hDer).1
  rw [senMatrixAt_zero] at hDz
  have hW : ∀ σ ∈ Hz, ∀ i j, fibreMatrix p U 0 σ i j = (rankOneBaseCp p).ι (a σ j i) :=
    fun σ hσ i j => hF0' σ (hHzH hσ) i j
  have hE := hRing hp2 H a hMod1 k Θ hΘm hΘd Hz (fibreMatrix p U 0) (senMatrixConstTerm p Th) hHzo hHzH hW hDz
  refine hAsm hp2 H a U hMod k Th hIsMat hDer (senMatrixConstTerm p Th) ?_ v hv
  intro f u w hf hu hw hfuw
  rw [hLeib hp2 H a U hMod k Θ hΘm hΘd Th hIsMat hDer f u w hf hu hw hfuw, hE f hf]

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
