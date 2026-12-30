import Gln.Functoriality.SmallRank.Statements.SerreFontaineMazur.OrdinaryLevelPrimeToP
open NumberField IsDedekindDomain Filter
open scoped Pointwise
noncomputable section
namespace TotallyRealModularity
variable {F : Type} [Field F] [NumberField F] {p : ℕ} (r : Γ F →* GL (Fin 2) (ZMod p)) (P : Ideal (𝓞 (AlgebraicClosure F)))
def Inert (σ : Γ F) : Prop := ∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ∈ P
def IsPeuRamifieeOnInertia : Prop := ∃ (X : GL (Fin 2) (ZMod p)) (ζ y : 𝓞 (AlgebraicClosure F)), IsPrimitiveRoot ζ p ∧ y ∉ P ∧
  ∀ σ : Γ F, Inert P σ → ∃ κ : ℕ, σ • y = ζ ^ κ * y ∧ (X * r σ * X⁻¹).val = !![(r σ).val.det, (κ : ZMod p); 0, 1]
def HasLevelTwoFundamentalCharacters : Prop := ∃ π : 𝓞 (AlgebraicClosure F), π ^ (p ^ 2 - 1) = p ∧ ∀ σ : Γ F, Inert P σ →
  ∀ ω : 𝓞 (AlgebraicClosure F), σ • π = ω * π → ((r σ).val.trace.val : 𝓞 (AlgebraicClosure F)) - (ω + ω ^ p) ∈ P
def SerreFlat : Prop := ∃ C : ℕ, ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (p : ℕ) [Fact p.Prime]
  (r : Γ F →* GL (Fin 2) (ZMod p)) (ι : PadicAlgCl p ≃+* ℂ), C < p → Splits F p → Large r →
  (∀ (σ : Γ F) (ζ : AlgebraicClosure F), ζ ^ p = 1 → σ ζ = ζ ^ (r σ).val.det.val) →
  (∀ P : Ideal (𝓞 (AlgebraicClosure F)), P.IsMaximal → (p : 𝓞 (AlgebraicClosure F)) ∈ P → IsPeuRamifieeOnInertia r P ∨ HasLevelTwoFundamentalCharacters r P) →
  ∃ φ : GT.G F → ℂ, IsForm φ ∧ PrimeTo p φ ∧ ∀ᶠ v in cofinite, ∃ c : ℂ, IsSphericalHeckeEigenvector φ v c ∧
    ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v, ‖ι.symm c - ((r Φ.σ).val.trace.val : PadicAlgCl p)‖ < 1
end TotallyRealModularity
