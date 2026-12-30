import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TwistedVectorStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.Statement

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def SurfaceWeightOneVectorAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ → SurfSys p ⊤ g a b → AbsoluteGrothendieck.InertiaProjectiveLifting.ActsOnFormByCyclotomicChar p ρ a b →
    OnlyWeightsZeroOne p ρ → ∀ V : Subgroup F, IsOpen (V : Set F) → ∃ c : ℝ, ∀ (k : ℕ) (V' S : Subgroup F),
      (∀ v, v ∈ V' ↔ v ∈ V ∧ ∀ l, DeterminantFactorization.AbH p ρ V l → (p : ℤ_[p]) ^ k ∣ l v) → V' ≤ S → S ≤ V →
      ∀ (Ω : Type) [NormedField Ω] [NormedAlgebra ℂ_[p] Ω] [IsUltrametricDist Ω] (Y : ContinuousPadicComplexHoms p V' →ₗ[ℂ_[p]] Ω),
        (∀ φ : ContinuousPadicComplexHoms p V', (φ : V' → ℂ_[p]) ∈ HomsOfWeight₂ p ρ V' 0 → Y φ = 0) →
        (∀ s ∈ S, ∀ φ φ' : ContinuousPadicComplexHoms p V', (∀ u u' : V', (u' : F) = s * u * s⁻¹ →
          (φ' : V' → ℂ_[p]) u = (φ : V' → ℂ_[p]) u') → Y φ' = Y φ) →
        ∀ C : ℝ, (∀ (l : F → ℤ_[p]) (φ : ContinuousPadicComplexHoms p V'), DeterminantFactorization.AbH p ρ V' l →
          (∀ u : V', (φ : V' → ℂ_[p]) u = padicIntToComplexPadic p (l u)) → ‖Y φ‖ ≤ C) →
        ∀ (l : F → ℤ_[p]) (φ : ContinuousPadicComplexHoms p V'), DeterminantFactorization.AbH p ρ V l → (∀ u : V', (φ : V' → ℂ_[p]) u = padicIntToComplexPadic p (l u)) →
          ‖Y φ‖ ≤ (p : ℝ) ^ (2 * (k : ℝ) + c) * C / (V'.relIndex S : ℝ)

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q
