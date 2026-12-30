import Mathlib
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.Statement
import Gln.Functoriality.SmallRank.Statements.ArtinConjecture.Statement
open NumberField IsDedekindDomain Filter
open scoped Pointwise
noncomputable section
namespace TotallyRealModularity
variable {F : Type} [Field F] [NumberField F]
def IsForm (φ : GT.G F → ℂ) : Prop := GT.IsCusp φ ∧ (∀ z g, φ (GT.diag z z * g) = φ g) ∧ (∀ w hw, IsLowestWeightTwoAt φ w hw) ∧
  ∀ v, IsOpen {k | ∀ g, φ (g * GT.jFin v k) = φ g}
def IsSphericalHeckeEigenvector (φ : GT.G F → ℂ) (v : HeightOneSpectrum (𝓞 F)) (c : ℂ) : Prop :=
  (∀ (k : GL (Fin 2) (v.adicCompletionIntegers F)) g,
    φ (g * GT.jFin v (Matrix.GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype k)) = φ g) ∧
  ∀ ϖ : (v.adicCompletion F)ˣ, Valued.v ϖ.val = WithZero.exp (-1 : ℤ) → ∀ g, GT.heckeT v ϖ φ g = c * φ g
variable (F) in
abbrev Γ : Type := Gal(AlgebraicClosure F/F)
variable (F) in
def Splits (p : ℕ) : Prop := ∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal →
  Ideal.absNorm v.asIdeal = p ∧ (p : 𝓞 F) ∉ v.asIdeal ^ 2
def Ordinary {A : Type} [Field A] (p : ℕ) (ρ : Γ F →* GL (Fin 2) A) (far : A → Prop) : Prop :=
  ∀ P : Ideal (𝓞 (AlgebraicClosure F)), P.IsMaximal → (p : 𝓞 (AlgebraicClosure F)) ∈ P → ∃ X : GL (Fin 2) A,
    (∀ σ : Γ F, σ • P = P → (X * ρ σ * X⁻¹).val 1 0 = 0) ∧
    (∀ σ : Γ F, (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ∈ P) → (X * ρ σ * X⁻¹).val 1 1 = 1) ∧
    ∃ σ : Γ F, σ • P = P ∧ far ((X * ρ σ * X⁻¹).val 1 1 ^ 2)
def Large {p : ℕ} (r : Γ F →* GL (Fin 2) (ZMod p)) : Prop := IsOpen (r.ker : Set (Γ F)) ∧
  ∀ s : GL (Fin 2) (ZMod p), s.val.det = 1 → s ∈ r.range
def SerreOrd : Prop := ∃ C : ℕ, ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (p : ℕ) [Fact p.Prime]
  (r : Γ F →* GL (Fin 2) (ZMod p)) (ι : PadicAlgCl p ≃+* ℂ), C < p → Splits F p → Large r →
  (∀ (σ : Γ F) (ζ : AlgebraicClosure F), ζ ^ p = 1 → σ ζ = ζ ^ (r σ).val.det.val) → Ordinary p r (· ≠ 1) →
  ∃ φ : GT.G F → ℂ, IsForm φ ∧ ∀ᶠ v in cofinite, ∃ c : ℂ, IsSphericalHeckeEigenvector φ v c ∧ ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v,
    ‖ι.symm c - ((r Φ.σ).val.trace.val : PadicAlgCl p)‖ < 1
def FontaineMazurOrd : Prop := ∃ C : ℕ, ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (p : ℕ) [Fact p.Prime]
  (ρ : Γ F →* GL (Fin 2) (PadicAlgCl p)) (r : Γ F →* GL (Fin 2) (ZMod p)) (ι : PadicAlgCl p ≃+* ℂ), C < p → Splits F p →
  Continuous ρ → (∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ P : Ideal (𝓞 (AlgebraicClosure F)), P.IsPrime →
    P.LiesOver v.asIdeal → ∀ σ : Γ F, (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ∈ P) → ρ σ = 1) →
  (∀ σ : Γ F, (ρ σ).val.det = algebraMap ℚ_[p] (PadicAlgCl p)
    ((cyclotomicCharacter (AlgebraicClosure F) p σ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p])) →
  Large r → (∀ σ : Γ F, ‖(ρ σ).val.trace - ((r σ).val.trace.val : PadicAlgCl p)‖ < 1) →
  Ordinary p ρ (fun z => ¬ ‖z - 1‖ < 1) →
  ∃ φ : GT.G F → ℂ, IsForm φ ∧ ∀ᶠ v in cofinite, ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v, IsSphericalHeckeEigenvector φ v (ι (ρ Φ.σ).val.trace)
end TotallyRealModularity
