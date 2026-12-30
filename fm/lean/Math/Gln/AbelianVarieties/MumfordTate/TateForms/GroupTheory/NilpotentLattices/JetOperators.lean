import Gln.AbelianVarieties.MumfordTate.TateForms.GroupTheory.NilpotentLattices.Defs

open Matrix Topology Filter Metric PowerSeries
open scoped Pointwise ContDiff

noncomputable section
namespace MumfordTateTateForms.V.Pu

variable {G : Type} [Group G] {s : ℕ} {K : IntermediateField ℚ ℂ}

open Classical in
def FiniteGroupJetOperator (L : IntermediateField K ℂ) {Q : Type} [Group Q] [Fintype Q]
    (aut : (ℂ ≃ₐ[K] ℂ) →* MulAut Q) (S : Set Q) (γ : Q) (C c : ℝ) (τ m : ℕ) : Prop :=
  ∃ θ A : Matrix (Q × Fin (τ * m)) (Q × Fin (τ * m)) ℂ,
    Gate (fun z => z ∈ L ∧ IsSmallAlgebraicInteger (Real.exp (C * τ ^ 2 * m * (1 + Real.log (Fintype.card Q)))) z)
      (fun z => z ∈ L) (C * τ * m * Fintype.card Q) θ ∧
    (∀ (σ : ℂ ≃ₐ[K] ℂ) x y, σ (θ x y) = θ (aut σ x.1, x.2) (aut σ y.1, y.2)) ∧
    ((θ - A).rank : ℝ) ≤ C * m * Fintype.card Q ∧
    (∀ x y, ‖A x y - if x.1 * γ = y.1 ∧ x.2 = y.2 then 1 else 0‖
      ≤ Real.exp (C * τ * m - c * τ ^ 2 * m)) ∧
    ∀ (R : ℕ) x y, x.1⁻¹ * y.1 ∉ S ^ (R ^ 2) → ‖A x y‖ ≤ Real.exp (C * τ ^ 2 * m - c * m * R)

def Ops (Γ : Subgroup G) [Γ.Normal] [Fintype (G ⧸ Γ)] (aut : (ℂ ≃ₐ[K] ℂ) →* MulAut (G ⧸ Γ))
    (S : Set G) (C c : ℝ) : Prop :=
  ∃ L : IntermediateField K ℂ, FiniteDimensional K L ∧ IsGalois K L ∧
    (∀ σ : ℂ ≃ₐ[K] ℂ, (∀ z ∈ L, σ z = z) → aut σ = 1) ∧
    ∀ τ ≥ 1, ∃ m₀, ∀ m ≥ m₀, ∀ γ ∈ S, FiniteGroupJetOperator L aut (QuotientGroup.mk '' S) (γ : G ⧸ Γ) C c τ m

variable {X : NilLat G s}

def NilData (Y : NilRep K X) : Prop :=
  ∃ C c : ℝ, 0 < c ∧ ∀ N : ℕ, N ≠ 0 → ∃ (_ : Fintype (G ⧸ (X.red N).ker))
    (aut : (ℂ ≃ₐ[K] ℂ) →* MulAut (G ⧸ (X.red N).ker)),
    (∀ σ (γ γ' : G), aut σ γ = γ' → Y.r N σ * (X.red N γ).1 = (X.red N γ').1 * Y.r N σ) ∧
    Ops (X.red N).ker aut X.S C c

def Core : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K], Complex.I ∈ K →
    ∀ (G : Type) [Group G] (s : ℕ) (X : NilLat G s) (Y : NilRep K X) (l l' : ℕ),
      l.Prime → l'.Prime → NilData Y → ShortFixed Y.r l l'

end MumfordTateTateForms.V.Pu
