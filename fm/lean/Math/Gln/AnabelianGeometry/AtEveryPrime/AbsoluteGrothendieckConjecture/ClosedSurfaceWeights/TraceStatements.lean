import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.TraceStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.Statement

namespace AbsoluteGrothendieck.ProcyclicUniformWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def GaloisSenOperatorTraceEqOneAtEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ →
    ∀ (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
      [T2Space Ph] [TotallyDisconnectedSpace Ph] (g : ℕ) (gen : Fin g × Fin 2 → Ph)
      (pr : Ph →* F) (ρt : H0 →* MulAut Ph) (e : Multiplicative ℤ_[p] →* Ph),
      IsSpecialLift p ρ Ph g gen pr ρt e →
    ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → ∀ (d : F)
      (Th c : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)), ThSpec p ρ N Th → CSpecC p N d c →
      (∀ n ∈ N, d * n ∉ GaloisEigenclassElements p ρ) →
      LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) (Th * c) = 1

open scoped Classical in
def IsotypicWeightMultiplicityAtEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ →
    ∀ (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
      [T2Space Ph] [TotallyDisconnectedSpace Ph] (g : ℕ) (gen : Fin g × Fin 2 → Ph)
      (pr : Ph →* F) (ρt : H0 →* MulAut Ph) (e : Multiplicative ℤ_[p] →* Ph),
      IsSpecialLift p ρ Ph g gen pr ρt e → NoStableMaximalProcyclicClass p ρ →
    ∃ s : ℤ → ℕ, {k | s k ≠ 0}.Finite ∧ (∀ k, s k = s (1 - k)) ∧
      ∀ V M : Subgroup F, IsOpen (V : Set F) → IsOpen (M : Set F) → M.Normal → M ≤ V →
        ∀ ψ : V →* ℂ_[p]ˣ, (∀ m : V, (m : F) ∈ M → ψ m = 1) →
        ∀ Th, ThSpec p ρ M Th → ∀ k : ℤ,
          Module.finrank ℂ_[p] (Module.End.eigenspace Th (k : ℂ_[p]) ⊓ Iso p M V ψ :
              Submodule ℂ_[p] (ContinuousPadicComplexHoms p M)) =
            V.index * s k + if ψ = 1 then (if k = 0 then 1 else 0) + (if k = 1 then 1 else 0) else 0

def IsotypicWeightsOfFinitenessAtEveryPrime : Prop := OrthogonalProcyclicFiniteness p → IsotypicWeightMultiplicityAtEveryPrime p

end

end AbsoluteGrothendieck.ProcyclicUniformWeights
