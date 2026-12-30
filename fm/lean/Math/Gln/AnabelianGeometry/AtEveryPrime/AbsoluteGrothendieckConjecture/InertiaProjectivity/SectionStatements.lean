import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SectionStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.Statement


namespace AbsoluteGrothendieck.InertiaProjectiveLifting
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def UnderNoStableClassCyclotomicH2AtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ → SurfSys p ⊤ g a b → ActsOnFormByCyclotomicChar p ρ a b →
    NoStableMaximalProcyclicClass p ρ → (∀ d ∈ GaloisEigenclassElements p ρ, d = 1) ∧ ∃ s : ℤ → ℕ, {k | s k ≠ 0}.Finite ∧ (∀ k, s k = s (1 - k)) ∧
      (∑ᶠ k, s k) + 2 = 2 * g ∧
      ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → ∀ Th, ThSpec p ρ N Th → ∀ k : ℤ,
        mult p N Th k = N.index * s k + (if k = 0 then 1 else 0) + (if k = 1 then 1 else 0)

end

end AbsoluteGrothendieck.InertiaProjectiveLifting
