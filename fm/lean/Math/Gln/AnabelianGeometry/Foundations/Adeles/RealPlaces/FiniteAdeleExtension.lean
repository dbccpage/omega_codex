import Mathlib
import Gln.AnabelianGeometry.Foundations.Adeles.RealPlaces.LocalComponent
noncomputable section
open Classical NumberField TensorProduct
namespace PadicSections.G.HilbertFormsSmallSlope
open PadicSections.G.HilbertFormsHodgeTate hiding G1 IsSmallSlopeEigenform HeckeSemisimplicity
open QuaternionEmbeddingHasseTheta (FiniteAdeles₁₀ IntegralFiniteAdeles₇ ih)
open CuspFormModules (AdelicGLTwo₃ Au mk an lo IsRayCharacter₂)
open CompatibleSystemConstruction (FinitePrime₆ od)

def realPlaceExtendsToFiniteAdeles : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qc →+* ℂ_[l]) (F : Type) [Field F] [NumberField F],
  ∃ t : HilbertQuasimodularForms.T F → FiniteAdeles₁₀ F →+* ℂ_[l], IsLocalComponentEmbedding j t

def ge1Near : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qc →+* ℂ_[l]) (F : Type) [Field F] [NumberField F] (V : HilbertQuasimodularForms.T F → ℤ)
  (t : HilbertQuasimodularForms.T F → FiniteAdeles₁₀ F →+* ℂ_[l]), l ≠ 2 → IsTotallyReal F → EvenDegreeTwoPrimesParity (F := F) j V → IsLocalComponentEmbedding j t → ∃ M₀ : ℕ, M₀ ≠ 0 ∧ ∀ y : (FiniteAdeles₁₀ F)ˣ,
    (CuspFormModules.MemPrincipalCongruenceGLTwo M₀ (an (y : FiniteAdeles₁₀ F)) ∨ CuspFormModules.MemPrincipalCongruenceGLTwo M₀ (an ((y : FiniteAdeles₁₀ F) ^ 2))) → ‖∏ τ, t τ y ^ (V τ - 2) - 1‖ < 1

def ge1Glob : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qc →+* ℂ_[l]) (F : Type) [Field F] [NumberField F] (V : HilbertQuasimodularForms.T F → ℤ),
  l ≠ 2 → IsTotallyReal F → EvenDegreeTwoPrimesParity (F := F) j V → ∃ N₀ : ℕ, N₀ ≠ 0 ∧ ∀ (c : F) (b : Qc), HilbertQuasimodularForms.IsTotallyPositiveElement c →
    CuspFormModules.MemPrincipalCongruenceGLTwo N₀ (an (algebraMap F (FiniteAdeles₁₀ F) c)) → (b : ℂ) = Cv.hp V 2 c → ‖j b - 1‖ < 1

def squareMulIdeleNearOneIsSquare : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ M₂ : ℕ, M₂ ≠ 0 ∧
  ∀ (c : F) (z u : (FiniteAdeles₁₀ F)ˣ), CuspFormModules.MemPrincipalCongruenceGLTwo M₂ (an (u : FiniteAdeles₁₀ F)) → algebraMap F _ c = ((z ^ 2 * u : (FiniteAdeles₁₀ F)ˣ) : FiniteAdeles₁₀ F) → IsSquare c

def ge1Ext : Prop := ∀ (G K P : Type) [CommGroup G] [CommGroup K] [CommGroup P] (R : Subgroup K) (B : Subgroup G)
  (χ : G →* K) (ι : P →* G) (a : P →* K) (b : B →* K),
  (∀ (x : K) (n : ℕ), 0 < n → ∃ y, y ^ n = x) → (∀ x ∈ R, ∀ n : ℕ, 0 < n → ∃ y ∈ R, y ^ n = x) →
  (∀ x : K, x ^ 2 = 1 → x ∈ R) → (∀ p (h : ι p ∈ B), a p = b ⟨ι p, h⟩) →
  (∀ p, χ (ι p) = a p ^ 2) → (∀ g : B, χ g = b g ^ 2) →
  ∃ e : G →* K, (∀ p, e (ι p) = a p) ∧ (∀ g : B, e g = b g) ∧ ∀ g, χ g * (e g ^ 2)⁻¹ ∈ R

end PadicSections.G.HilbertFormsSmallSlope
