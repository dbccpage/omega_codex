import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.Statement


namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.InertiaProjectiveLifting AbsoluteGrothendieck.ProPTreeDecomposition

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ZerosStatementAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ → SurfSys p ⊤ g a b → ActsOnFormByCyclotomicChar p ρ a b →
    ∀ s : ℤ → ℕ, {k | s k ≠ 0}.Finite → Unif p ρ s → 1 ≤ s 0

def WeightTheoremNoStableClassAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ → SurfSys p ⊤ g a b → ActsOnFormByCyclotomicChar p ρ a b →
    NoStableMaximalProcyclicClass p ρ → (∀ d ∈ GaloisEigenclassElements p ρ, d = 1) ∧ (∃ s : ℤ → ℕ, {k | s k ≠ 0}.Finite ∧ (∀ k, s k = s (1 - k)) ∧
      (∑ᶠ k, s k) + 2 = 2 * g ∧ 1 ≤ s 0 ∧ Unif p ρ s) ∧ (g = 2 → OnlyWeightsZeroOne p ρ) ∧
      ∀ V : Subgroup F, IsOpen (V : Set F) → (∀ Th, ThSpec p ρ V Th → ∀ k : ℤ, k ≠ 0 → k ≠ 1 →
        mult p V Th k = 0) → OnlyWeightsZeroOne p ρ

end

end AbsoluteGrothendieck.SenWeightsSurfaceGroups
