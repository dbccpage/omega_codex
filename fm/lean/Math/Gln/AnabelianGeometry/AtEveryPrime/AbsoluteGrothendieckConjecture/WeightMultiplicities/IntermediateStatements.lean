import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.IntermediateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.InterpolationStatements


namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.InertiaProjectiveLifting AbsoluteGrothendieck.ProPTreeDecomposition Polynomial Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def UniformMultiplicitiesBoundWeightsAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ →
    ∀ (s : ℤ → ℕ) (S : Finset ℤ), Unif p ρ s → s 0 = 0 → (∀ k, s k ≠ 0 → k ∈ S) → 0 ∈ S → 1 ∈ S →
    ∀ V : Subgroup F, IsOpen (V : Set F) → HasWeightsIn₂ p ρ V S

def HypothesesPassToLargeGenusAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ → SurfSys p ⊤ g a b → ActsOnFormByCyclotomicChar p ρ a b →
    ∀ B : ℕ, ∃ (V : Subgroup F) (H1 : Subgroup (padicInertiaSubgroup p)) (ρ1 : H1 →* MulAut V) (g' : ℕ)
      (a' b' : Fin g' → (⊤ : Subgroup V)), IsOpen (V : Set F) ∧ B ≤ g' ∧ SurfaceGroupGaloisHypothesesAtEveryPrime p H1 V ρ1 ∧
      SurfSys p ⊤ g' a' b' ∧ ActsOnFormByCyclotomicChar p ρ1 a' b' ∧ ∀ S, HasWeightsIn₂ p ρ V S → HasWeightsIn₂ p ρ1 ⊤ S

def RankAtMostOneAtCharacterAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (hG : SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ)
    (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
    [T2Space Ph] [TotallyDisconnectedSpace Ph] (g : ℕ) (gen : Fin g × Fin 2 → Ph)
    (pr : Ph →* F) (ρt : H0 →* MulAut Ph) (e : Multiplicative ℤ_[p] →* Ph) (V : Subgroup F)
    (d : ℕ) (gt : Fin d → V.comap pr) (H : Subgroup (padicInertiaSubgroup p)) a U (n : ℕ) Th,
    FreeCoverSenDerivativeDataAtEveryPrime p ρ hG.1 Ph g gen pr ρt e V d gt H a U n Th → ∀ S : Finset ℤ, HasWeightsIn₂ p ρ V S →
    ∀ ψ : V →* ℂ_[p]ˣ, IsLocallyConstant ψ → (∀ v, ψ v ^ (p ^ n) = 1) →
      (fun k => (ψ (comapProjection pr V (gt k)) : ℂ_[p]) - 1) ᵥ* Matrix.of (senMatrixAt p (sharpRootEpsilonSubOneAtEveryPrime p hG.1 n)
          (fun k => (ψ (comapProjection pr V (gt k)) : ℂ_[p]) - 1) Th) = 0 ∧
      (aeval (Matrix.of (senMatrixAt p (sharpRootEpsilonSubOneAtEveryPrime p hG.1 n)
          (fun k => (ψ (comapProjection pr V (gt k)) : ℂ_[p]) - 1) Th)) (fS S)).rank ≤ 1

def GenusBoundedByWeightsAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ → SurfSys p ⊤ g a b → ActsOnFormByCyclotomicChar p ρ a b →
    ∀ S : Finset ℤ, HasWeightsIn₂ p ρ ⊤ S → 2 * g ≤ S.card + 2

end

end AbsoluteGrothendieck.SenWeightsSurfaceGroups
