import Gln.AnabelianGeometry.TeichmullerForms.Prym.Defs
import Gln.AnabelianGeometry.TeichmullerForms.Prym.RiemannSurface
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Torus

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Rigidity RiemannSurface Siegel Matrix Topology ComplexConjugate

variable {ι : Type} [Fintype ι]

variable {F : Type} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F]

def IsAbelMap (x : F) (u : ι → F) (τ : Matrix ι ι ℂ) (φ : Place ℂ F → ι → ℂ) : Prop :=
  ∀ v, ∃ f : ℂ → ι → ℂ, AnalyticAt ℂ f 0 ∧ deriv f 0 = (fun i => form x (u i) v) ∧
    ∀ᶠ w in 𝓝 v, φ w - f (w.eval (uniformizer v)) ∈ (periodVector τ).range

structure IsNormalised (c : ℕ) (x : F) (u : ι → F) (τ : Matrix ι ι ℂ) : Prop where
  mem : τ ∈ upperHalfSpace ι
  transcendental : Transcendental ℂ x
  holomorphic : ∀ i, u i ∈ sections (canonicalDivisor ℂ x)
  exists_abelMap : ∃ φ, IsAbelMap x u τ φ
  gram : ∀ i j, (surface F).int (fun v => form x (u i) v * conj (form x (u j) v)) = c * ((τ i j).im : ℂ)

variable (p : ℕ) {G : Type} [Group G] (Λ : Subgroup G) [MulSemiringAction G F] [SMulCommClass G ℂ F]

structure IsPrymBasis (c : ℕ) (x : F) (u : ι → F) (τ : Matrix ι ι ℂ) : Prop extends IsNormalised c x u τ where
  invariant : ∀ γ : G, γ • x = x
  span_eq : .span ℂ (Set.range u) = sections (canonicalDivisor ℂ x) ⊓ prymPart Λ ℂ F

variable (F)

def IsPrymPeriod (τ : Matrix ι ι ℂ) : Prop := ∃ (k : ℕ) (x : F) (u : ι → F), IsPrymBasis Λ (p ^ k) x u τ

end MainClauses.AnabelianReciprocity.Forms.Prym
