import Gln.AnabelianGeometry.TeichmullerForms.Theta.Defs
import Gln.AnabelianGeometry.TeichmullerForms.Theta.HankelRank.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta
open Filter MeasureTheory Nil Siegel Topology

variable {p : ℕ} [Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d]

def IsHalfFamily (δ : ℚ_[p]) (K : Set ((d → ℚ_[p]) → ℂ)) : Prop :=
  ∃ C ⊆ upperHalfSpace d, IsCompact C ∧ ∃ B : ℝ, ∀ ϑ ∈ K, ∃ τ ∈ C, ∃ (ι : _) (κ : ℂ),
    IsHalf δ ι ∧ ‖κ‖ ≤ B ∧ ∀ y, ϑ y = κ * theta τ (ι y)

def IsThetaIntegral (δ : ℚ_[p]) (c : ℕ) {n : ℕ} (F : (Fin n → d → ℚ_[p]) → ℂ) : Prop :=
  ∃ K : Set ((d → ℚ_[p]) → ℂ), IsCompact K ∧ IsHalfFamily δ K ∧ (∀ ϑ ∈ K, IsHomogeneous δ c ϑ) ∧
    ∃ μ : Measure K, IsFiniteMeasure μ ∧ ∀ y, F y = ∫ ϑ, tensorPower n ϑ.1 y ∂μ

variable (d)

def FiniteLeaves (δ : ℚ_[p]) (c n : ℕ) : Prop :=
  ∀ φ : (Fin n → d → ℚ_[p]) → Qbar, IsMoment p φ →
    (∀ᵐ σ : Embedding, IsThetaIntegral δ c fun y => σ (φ y)) → ∃ G, φ =ᶠ[conull _] G ∧
      ∀ᵐ σ : Embedding, (fun y => σ (G y)) ∈ Submodule.span ℂ (tensorPower n '' {ϑ | IsHalfTheta δ ϑ})

def IndependentPowers (δ : ℚ_[p]) (n : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] (ϑ : I → (d → ℚ_[p]) → ℂ) (a : I → ℂ), (∀ i, IsHalfTheta δ (ϑ i) ∧ ϑ i ≠ 0) →
    (∀ i j (κ : ℂ), ϑ i = κ • ϑ j → i = j) →
    Tendsto (fun y => ∑ i, a i * tensorPower n (ϑ i) y) (conull _) (𝓝 0) → a = 0

end MainClauses.AnabelianReciprocity.Forms.Theta
