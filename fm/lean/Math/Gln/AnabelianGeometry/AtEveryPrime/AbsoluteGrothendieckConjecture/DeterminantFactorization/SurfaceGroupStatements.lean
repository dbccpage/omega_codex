import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroupStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement

namespace AbsoluteGrothendieck.DeterminantFactorization
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.InertiaProjectiveLifting
  AbsoluteGrothendieck.SenOperatorTraceBound

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def WeightOneHomWithCuspsAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x → OnlyWeightsZeroOne p ρ →
    ∀ N : Subgroup F, IsClosed (N : Set F) → (¬ ∃ c : F, N ≤ Cyc c) → ∀ 𝒰 : Set (Subgroup F), Cof 𝒰 →
      ∀ B : ℕ, ∃ U ∈ 𝒰, Many p ρ (Cusp x) N U B

def WeightOneHomClosedAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ → SurfSys p ⊤ g a b → ActsOnFormByCyclotomicChar p ρ a b → OnlyWeightsZeroOne p ρ →
    ∀ N : Subgroup F, IsClosed (N : Set F) → (¬ ∃ c : F, N ≤ Cyc c) → ∀ 𝒰 : Set (Subgroup F), Cof 𝒰 →
      ∀ B : ℕ, ∃ U ∈ 𝒰, Many p ρ ∅ N U B

def WeightOneFixedVectorAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ → OnlyWeightsZeroOne p ρ → ∃ c : ℝ, ∀ (k : ℕ) (V' S : Subgroup F),
      (∀ v, v ∈ V' ↔ ∀ l, AbH p ρ ⊤ l → (p : ℤ_[p]) ^ k ∣ l v) → V' ≤ S →
      ∀ (Ω : Type) [NormedField Ω] [NormedAlgebra ℂ_[p] Ω] [IsUltrametricDist Ω] (Y : ContinuousPadicComplexHoms p V' →ₗ[ℂ_[p]] Ω),
        (∀ φ : ContinuousPadicComplexHoms p V', (φ : V' → ℂ_[p]) ∈ HomsOfWeight₂ p ρ V' 0 → Y φ = 0) →
        (∀ s ∈ S, ∀ φ φ' : ContinuousPadicComplexHoms p V', (∀ u u' : V', (u' : F) = s * u * s⁻¹ →
          (φ' : V' → ℂ_[p]) u = (φ : V' → ℂ_[p]) u') → Y φ' = Y φ) →
        ∀ C : ℝ, (∀ (l : F → ℤ_[p]) (φ : ContinuousPadicComplexHoms p V'), AbH p ρ V' l →
          (∀ u : V', (φ : V' → ℂ_[p]) u = padicIntToComplexPadic p (l u)) → ‖Y φ‖ ≤ C) →
        ∀ (l : F → ℤ_[p]) (φ : ContinuousPadicComplexHoms p V'), AbH p ρ ⊤ l → (∀ u : V', (φ : V' → ℂ_[p]) u = padicIntToComplexPadic p (l u)) →
          ‖Y φ‖ ≤ (p : ℝ) ^ ((k : ℝ) + c) * C / (V'.relIndex S : ℝ)

end

end AbsoluteGrothendieck.DeterminantFactorization
