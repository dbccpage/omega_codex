import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.TraceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.FamilyStatement

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.SenOperatorTrace
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments
  AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def gt_IsHaar {F : Type} [Group F] [TopologicalSpace F] (Ha : Dist p F) : Prop :=
  ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → ∀ (d : F) (f : LocallyConstant F ℂ_[p]),
    IsInd p f {x | d⁻¹ * x ∈ N} → Ha f = (N.index : ℂ_[p])⁻¹

def existsHaarDistribution : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    GalHypS p H0 F ρ → ∃ Ha : Dist p F, gt_IsHaar p Ha ∧
      (∀ g : F, Inv p Ha fun x => g * x * g⁻¹) ∧
      ∀ V : Subgroup F, IsOpen (V : Set F) → HasIntegralCharacterTransform p Ha V ∧
        ∀ σ : H0, IsCharacterEquivariant p (ρ σ) (cyclotomicCharPadicInt₃ p σ) Ha V

def gt_InterpT_Cut : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    GalHypS p H0 F ρ →
    ∀ (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
      [T2Space Ph] [TotallyDisconnectedSpace Ph] (g : ℕ) (gen : Fin g × Fin 2 → Ph)
      (pr : Ph →* F) (ρt : H0 →* MulAut Ph) (e : Multiplicative ℤ_[p] →* Ph),
      IsSpecialLift p ρ Ph g gen pr ρt e →
    ∀ (Q₁ Ha : Dist p F), IsMomentDistribution p ρ 1 Q₁ → gt_IsHaar p Ha → ∀ (V : Subgroup F)
      (d : ℕ) (gt : Fin d → V.comap pr), IsOpen (V : Set F) → IsFreeProPBasis p (V.comap pr) d gt →
        ∃ C : ℝ, ∀ n : ℕ, ∃ f : MvPowerSeries (Fin d) ℂ_[p],
          f ∈ tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n) ∧
          polyradiusGaussNorm (fun _ => torsionPointRadius p n) f ≤ (p : ℝ) ^ ((n : ℝ) + C) ∧
          ∀ ψ ψ' : LocallyConstant F ℂ_[p], IsChr p V ψ → (∀ x ∈ V, ψ x ^ p ^ n = 1) →
            (∀ x, ψ' x = ψ x⁻¹) →
            evalCpPowerSeries p (fun k => ψ (pr (gt k : Ph)) - 1) f = (V.index : ℂ_[p]) * (Q₁ - Ha) ψ'

def firstMomentSubHaarOrderOne : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    GalHypS p H0 F ρ →
    ∀ (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
      [T2Space Ph] [TotallyDisconnectedSpace Ph] (g : ℕ) (gen : Fin g × Fin 2 → Ph)
      (pr : Ph →* F) (ρt : H0 →* MulAut Ph) (e : Multiplicative ℤ_[p] →* Ph),
      IsSpecialLift p ρ Ph g gen pr ρt e →
    ∀ (Q₁ Ha : Dist p F), IsMomentDistribution p ρ 1 Q₁ → gt_IsHaar p Ha → ∀ V : Subgroup F,
      IsOpen (V : Set F) → HasCosetGrowthOrder p (Q₁ - Ha) 1 V

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.SenOperatorTrace
