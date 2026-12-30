import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.Interpolation.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.WeightIdentity.Statement

namespace AbsoluteGrothendieck.SenOperatorClosedSurface
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments
  AbsoluteGrothendieck.SenOperatorFreeProP Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def SurfaceTraceIdentity : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    GalHypS p H0 F ρ → ∀ (j : ℕ) (Q : Dist p F), 1 ≤ j → IsMomentDistribution p ρ j Q →
    ∀ V : Subgroup F, IsOpen (V : Set F) → ∀ χ : V →* ℂ_[p]ˣ, IsPPowerOrderChar p V χ →
    ∀ ψ' : LocallyConstant F ℂ_[p], IsChr p V ψ' →
    (∀ v : V, ψ' v = (((χ v)⁻¹ : ℂ_[p]ˣ) : ℂ_[p])) →
    ∀ (e : ℕ) (ks : Fin e → ℤ), HasCohomologyWeights p ρ V χ e ks →
    (V.index : ℂ_[p]) * Q ψ' = ∑ i, ((ks i : ℤ) : ℂ_[p]) ^ j

def InterpS_Cut : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    GalHypS p H0 F ρ →
    ∀ (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
      [T2Space Ph] [TotallyDisconnectedSpace Ph] (g : ℕ) (gen : Fin g × Fin 2 → Ph)
      (pr : Ph →* F) (ρt : H0 →* MulAut Ph) (e : Multiplicative ℤ_[p] →* Ph),
      IsSpecialLift p ρ Ph g gen pr ρt e →
    ∀ (Qs : ℕ → Dist p F), (∀ j, IsMomentDistribution p ρ j (Qs j)) → ∀ (γ : ℤ[X]) (V : Subgroup F)
      (d : ℕ) (gt : Fin d → V.comap pr), IsOpen (V : Set F) → IsFreeProPBasis p (V.comap pr) d gt →
        ∃ C : ℝ, ∀ n : ℕ, ∃ f : MvPowerSeries (Fin d) ℂ_[p],
          f ∈ tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n) ∧
          polyradiusGaussNorm (fun _ => torsionPointRadius p n) f ≤
            (p : ℝ) ^ (((X * (X - 1) * γ).natDegree : ℝ) * n + C) ∧
          ∀ ψ ψ' : LocallyConstant F ℂ_[p], IsChr p V ψ → (∀ x ∈ V, ψ x ^ p ^ n = 1) →
            (∀ x, ψ' x = ψ x⁻¹) →
            evalCpPowerSeries p (fun k => ψ (pr (gt k : Ph)) - 1) f = (V.index : ℂ_[p]) * PolynomialMomentCombination p Qs γ ψ'

end
end AbsoluteGrothendieck.SenOperatorClosedSurface
