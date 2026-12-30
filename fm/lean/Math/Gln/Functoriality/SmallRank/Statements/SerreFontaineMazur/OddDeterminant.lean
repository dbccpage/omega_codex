import Gln.Functoriality.SmallRank.Statements.SerreFontaineMazur.SerreFiniteFlat
open NumberField IsDedekindDomain Filter
open NumberField.InfinitePlace.Completion
open scoped Pointwise
noncomputable section
namespace TotallyRealModularity
variable {F : Type} [Field F] [NumberField F]
def IsWeightTwoCuspFormWithCharacter (φ : GT.G F → ℂ) : Prop := GT.IsCusp φ ∧
  (∀ w hw, IsLowestWeightTwoAt φ w hw ∧ ∀ (t : ℝˣ) g, φ (g * GT.jInf w (ringEquivRealOfIsReal hw) (GT.diag t t)) = φ g) ∧
  ∀ v, IsOpen {k | ∀ g, φ (g * GT.jFin v k) = φ g}
def TotOdd {A : Type} [Field A] (ρ : Γ F →* GL (Fin 2) A) : Prop :=
  ∀ (φ : AlgebraicClosure F →+* ℂ) (c : Γ F), ComplexEmbedding.IsConj φ c → (ρ c).val.det = -1
def SerreFiniteFlatAnyCharacter : Prop := ∃ C : ℕ, ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (p : ℕ) [Fact p.Prime]
  (r : Γ F →* GL (Fin 2) (ZMod p)) (ι : PadicAlgCl p ≃+* ℂ), C < p → Splits F p → Large r → TotOdd r →
  (∀ P : Ideal (𝓞 (AlgebraicClosure F)), P.IsMaximal → (p : 𝓞 (AlgebraicClosure F)) ∈ P →
    (∀ σ : Γ F, Inert P σ → ∀ ζ : AlgebraicClosure F, ζ ^ p = 1 → σ ζ = ζ ^ (r σ).val.det.val) ∧
    (IsPeuRamifieeOnInertia r P ∨ HasLevelTwoFundamentalCharacters r P)) →
  ∃ φ : GT.G F → ℂ, IsWeightTwoCuspFormWithCharacter φ ∧ PrimeTo p φ ∧ ∀ᶠ v in cofinite, ∃ c : ℂ, IsSphericalHeckeEigenvector φ v c ∧
    ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v, ‖ι.symm c - ((r Φ.σ).val.trace.val : PadicAlgCl p)‖ < 1
def padicCyclotomicCharacter (p : ℕ) [Fact p.Prime] (σ : Γ F) : PadicAlgCl p :=
  algebraMap ℚ_[p] (PadicAlgCl p) ((cyclotomicCharacter (AlgebraicClosure F) p σ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p])
def FontaineMazurOrdinaryAnyCharacter : Prop := ∃ C : ℕ, ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (p : ℕ) [Fact p.Prime]
  (ρ : Γ F →* GL (Fin 2) (PadicAlgCl p)) (r : Γ F →* GL (Fin 2) (ZMod p)) (ι : PadicAlgCl p ≃+* ℂ), C < p → Splits F p →
  Continuous ρ → (∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ P : Ideal (𝓞 (AlgebraicClosure F)), P.IsPrime →
    P.LiesOver v.asIdeal → ∀ σ : Γ F, Inert P σ → ρ σ = 1) →
  (∃ n : ℕ, 0 < n ∧ ∀ σ : Γ F, (ρ σ).val.det ^ n = padicCyclotomicCharacter p σ ^ n) → TotOdd ρ →
  Large r → (∀ σ : Γ F, ‖(ρ σ).val.trace - ((r σ).val.trace.val : PadicAlgCl p)‖ < 1) →
  (∀ P : Ideal (𝓞 (AlgebraicClosure F)), P.IsMaximal → (p : 𝓞 (AlgebraicClosure F)) ∈ P → ∃ X : GL (Fin 2) (PadicAlgCl p),
    (∀ σ : Γ F, σ • P = P → (X * ρ σ * X⁻¹).val 1 0 = 0) ∧
    (∀ σ : Γ F, Inert P σ → (X * ρ σ * X⁻¹).val 0 0 = padicCyclotomicCharacter p σ ∧ (X * ρ σ * X⁻¹).val 1 1 = 1) ∧
    ∃ σ : Γ F, σ • P = P ∧ ¬ ‖(X * ρ σ * X⁻¹).val 0 0 - padicCyclotomicCharacter p σ * (X * ρ σ * X⁻¹).val 1 1‖ < 1) →
  ∃ φ : GT.G F → ℂ, IsWeightTwoCuspFormWithCharacter φ ∧ PrimeTo p φ ∧
    ∀ᶠ v in cofinite, ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v, IsSphericalHeckeEigenvector φ v (ι (ρ Φ.σ).val.trace)
end TotallyRealModularity
