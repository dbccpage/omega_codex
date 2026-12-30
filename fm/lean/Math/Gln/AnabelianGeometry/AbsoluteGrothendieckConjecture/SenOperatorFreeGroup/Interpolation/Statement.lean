import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.InterpolationBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.FreeBases
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main

namespace AbsoluteGrothendieck.SenOperatorFreeProP.BB
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments
  AbsoluteGrothendieck.SenOperatorFreeProP
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Interp_Cut : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    GalHyp p H0 F ρ → ∀ (j : ℕ) (Q : Dist p F), 1 ≤ j → IsMomentDistribution p ρ j Q →
      ∀ (V : Subgroup F) (d : ℕ) (g : Fin d → V), IsOpen (V : Set F) → IsFreeProPBasis p V d g →
        ∃ C : ℝ, ∀ n : ℕ, ∃ f : MvPowerSeries (Fin d) ℂ_[p],
          f ∈ tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n) ∧
          polyradiusGaussNorm (fun _ => torsionPointRadius p n) f ≤ (p : ℝ) ^ ((j : ℝ) * n + C) ∧
          ∀ ψ ψ' : LocallyConstant F ℂ_[p], IsChr p V ψ → (∀ x ∈ V, ψ x ^ p ^ n = 1) →
            (∀ x, ψ' x = ψ x⁻¹) →
            evalCpPowerSeries p (fun k => ψ (g k) - 1) f = (V.index : ℂ_[p]) * Q ψ'

end
end AbsoluteGrothendieck.SenOperatorFreeProP.BB
