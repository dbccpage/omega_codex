import Gln.Functoriality.SmallRank.Statements.SerreFontaineMazur.OrdinaryWeightTwo
open NumberField IsDedekindDomain Filter
noncomputable section
namespace TotallyRealModularity
def PrimeTo {F : Type} [Field F] [NumberField F] (p : ℕ) (φ : GT.G F → ℂ) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal → ∃ c, IsSphericalHeckeEigenvector φ v c
def SerreOrdinaryLevelPrimeToP : Prop := ∃ C : ℕ, ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (p : ℕ) [Fact p.Prime]
  (r : Γ F →* GL (Fin 2) (ZMod p)) (ι : PadicAlgCl p ≃+* ℂ), C < p → Splits F p → Large r →
  (∀ (σ : Γ F) (ζ : AlgebraicClosure F), ζ ^ p = 1 → σ ζ = ζ ^ (r σ).val.det.val) → Ordinary p r (· ≠ 1) →
  ∃ φ : GT.G F → ℂ, IsForm φ ∧ PrimeTo p φ ∧ ∀ᶠ v in cofinite, ∃ c : ℂ, IsSphericalHeckeEigenvector φ v c ∧
    ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v, ‖ι.symm c - ((r Φ.σ).val.trace.val : PadicAlgCl p)‖ < 1
def FontaineMazurOrdinaryLevelPrimeToP : Prop := ∃ C : ℕ, ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (p : ℕ) [Fact p.Prime]
  (ρ : Γ F →* GL (Fin 2) (PadicAlgCl p)) (r : Γ F →* GL (Fin 2) (ZMod p)) (ι : PadicAlgCl p ≃+* ℂ), C < p → Splits F p →
  Continuous ρ → (∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ P : Ideal (𝓞 (AlgebraicClosure F)), P.IsPrime →
    P.LiesOver v.asIdeal → ∀ σ : Γ F, (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ∈ P) → ρ σ = 1) →
  (∀ σ : Γ F, (ρ σ).val.det = algebraMap ℚ_[p] (PadicAlgCl p)
    ((cyclotomicCharacter (AlgebraicClosure F) p σ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p])) →
  Large r → (∀ σ : Γ F, ‖(ρ σ).val.trace - ((r σ).val.trace.val : PadicAlgCl p)‖ < 1) →
  Ordinary p ρ (fun z => ¬ ‖z - 1‖ < 1) →
  ∃ φ : GT.G F → ℂ, IsForm φ ∧ PrimeTo p φ ∧
    ∀ᶠ v in cofinite, ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v, IsSphericalHeckeEigenvector φ v (ι (ρ Φ.σ).val.trace)
end TotallyRealModularity
