import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement

namespace AbsoluteGrothendieck.DeterminantFactorization
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  MvPowerSeries Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def HomWeightExistsUniqueAtEveryPrime : Prop := 2 ≤ p → ∀ (H : Subgroup (padicInertiaSubgroup p)) (la : padicInertiaSubgroup p → ℚ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) →
  ContinuousOn la H → (∀ σ ∈ H, ∀ τ ∈ H, la (σ * τ) = la σ + la τ) →
    (∃! w : ℂ_[p], HasSenWeight p (fun σ => algebraMap ℚ_[p] ℂ_[p] (la σ)) w) ∧
    (∀ w : ℂ_[p], HasSenWeight p (fun σ => algebraMap ℚ_[p] ℂ_[p] (la σ)) w → ∀ σ ∈ H, σ • w = w) ∧
    (HasSenWeight p (fun σ => algebraMap ℚ_[p] ℂ_[p] (la σ)) 0 → ∀ σ ∈ H, la σ = 0)

def LevelWeightCoefficientsAtEveryPrime : Prop := 2 ≤ p → ∀ (h : ℕ) (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (ν : padicInertiaSubgroup p → padicIntMvPowerSeries p h) (n : ℕ), Act p H a → IsAugmentationAddCocycle p H a ν →
    ∃ (Gn : Subgroup (padicInertiaSubgroup p)) (ω : (Fin h → ZMod (p ^ n)) → padicInertiaSubgroup p → ℤ_[p]),
      IsOpen (Gn : Set (padicInertiaSubgroup p)) ∧ (∀ σ, σ ∈ Gn ↔ σ ∈ H ∧ isTrivialModPow p a n σ) ∧
      (∀ b, ContinuousOn (ω b) Gn ∧ ∀ σ ∈ Gn, ∀ τ ∈ Gn, ω b (σ * τ) = ω b σ + ω b τ) ∧
      (∀ σ ∈ H, ∀ ξ : Fin h → ℂ_[p], (∀ i, ξ i ^ p ^ n = 1) →
        ev p ξ (ν σ) = ∑ᶠ b : Fin h → ZMod (p ^ n), padicIntToComplexPadic p (ω b σ) * ∏ i, ξ i ^ (b i).val) ∧
      ∀ w : (Fin h → ZMod (p ^ n)) → ℂ_[p], (∀ b, HasSenWeight p (fun σ => padicIntToComplexPadic p (ω b σ)) (w b)) →
        ∀ ξ : Fin h → ℂ_[p], (∀ i, ξ i ^ p ^ n = 1) → ∀ δ : ℂ_[p],
          HasSenWeight p (fun σ => ev p ξ (ν σ)) δ ↔ δ = ∑ᶠ b : Fin h → ZMod (p ^ n), w b * ∏ i, ξ i ^ (b i).val

def SenWeightDeterminationAtEveryPrime : Prop := 2 ≤ p → ∀ (h : ℕ) (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (c ν : padicInertiaSubgroup p → padicIntMvPowerSeries p h), Act p H a → IsOneUnitMulCocycle p H a c → (∀ σ ∈ H, IsIntegralLogarithm p (c σ) (ν σ)) →
    IsAugmentationAddCocycle p H a ν ∧ (∃ γ : (Fin h → ℂ_[p]) → ℂ_[p], HasCharacterSenWeights p c γ) ∧
      ∀ γ : (Fin h → ℂ_[p]) → ℂ_[p], HasCharacterSenWeights p c γ ↔ HasCocycleWeights p ν γ

def DeterminantStatementAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x → GaloisEigenclassElements p ρ ⊆ Cusp x →
    ∀ (d : ℕ) (b : Fin d → (⊤ : Subgroup F)), IsFreeProPBasis p ⊤ d b →
    (∃ a U xv, IsFoxMatrixOfAction p ρ b a U ∧ Coord p b x xv) ∧
    ∀ (a : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) ℤ_[p]) (U : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) (padicIntMvPowerSeries p d))
      (xv : Fin n → Fin d → ℤ_[p]), IsFoxMatrixOfAction p ρ b a U → Coord p b x xv →
      ∃ (H : Subgroup (padicInertiaSubgroup p)) (w : ℤ) (c : padicInertiaSubgroup p → padicIntMvPowerSeries p d) (φ : Fin n → ℂ_[p] → ℂ_[p]), H ≤ H0 ∧
        (∀ σ ∈ H, (U σ).det = C ((inertiaCyclotomicChar p σ ^ w : ℤ_[p]ˣ) : ℤ_[p]) * c σ) ∧ DetData p H a xv c φ ∧
        ∀ (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ) (r : ℕ) (ks : Fin r → ℤ), IsPPowerOrderChar p ⊤ ψ → HasCohomologyWeights p ρ ⊤ ψ r ks →
          ∑ e, φ e (ψ ⟨x e, Subgroup.mem_top _⟩ : ℂ_[p]) = ((∑ i, ks i - w : ℤ) : ℂ_[p])

def CocycleSupportDecompositionAtEveryPrime : Prop := 2 ≤ p → ∀ (h n : ℕ) (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (x : Fin n → Fin h → ℤ_[p]) (ν : padicInertiaSubgroup p → padicIntMvPowerSeries p h) (φ : Fin n → ℂ_[p] → ℂ_[p]), 3 ≤ n →
    Act p H a → Cusps p H a x → IsAugmentationAddCocycle p H a ν → (∀ e, φ e 1 = 0) → HasCocycleWeights p ν (cuspWeightSum p x φ) →
    ∃ (μ : padicIntMvPowerSeries p h) (νc : Fin n → padicInertiaSubgroup p → padicIntMvPowerSeries p 1), constantCoeff μ = 0 ∧
      (∀ e, IsAugmentationAddCocycle p H (tw p 1) (νc e) ∧ HasCocycleWeights p (νc e) fun ξ => φ e (ξ 0)) ∧
      ∀ σ ∈ H, ν σ = ∑ e, push p ![x e] (νc e σ) + (push p (a σ) μ - μ)

end

end AbsoluteGrothendieck.DeterminantFactorization
