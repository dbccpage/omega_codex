import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.ColumnGroupStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.InterpolationStatements

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface Polynomial Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ColLift_Cut_atEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (hG : SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ)
    (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
    [T2Space Ph] [TotallyDisconnectedSpace Ph] (g : ℕ) (gen : Fin g × Fin 2 → Ph)
    (pr : Ph →* F) (ρt : H0 →* MulAut Ph) (e : Multiplicative ℤ_[p] →* Ph) (V : Subgroup F)
    (d : ℕ) (gt : Fin d → V.comap pr) (H : Subgroup (padicInertiaSubgroup p)) a U (n : ℕ) Th,
    FreeCoverSenDerivativeDataAtEveryPrime p ρ hG.1 Ph g gen pr ρt e V d gt H a U n Th →
    ∀ ψ : V →* ℂ_[p]ˣ, IsLocallyConstant ψ → (∀ v, ψ v ^ (p ^ n) = 1) →
    ∀ (m : ℕ) (ts : Fin m → Ph) (xs : Fin m → V.comap pr),
      (∀ t, (xs t : Ph) = ts t * AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x gen * (ts t)⁻¹) →
      ∃ Hy : Subgroup (padicInertiaSubgroup p), IsOpen (Hy : Set (padicInertiaSubgroup p)) ∧
        ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ Hy → ∀ φ ∈ crossedHomSubmodule p (V.comap pr) (ψ.comp (comapProjection pr V)),
          ∀ t, ∀ h : ρt σ (xs t : Ph) ∈ V.comap pr,
            φ ⟨ρt σ (xs t : Ph), h⟩ = cyclotomicCharCp p σ * φ (xs t)

end

end AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces
