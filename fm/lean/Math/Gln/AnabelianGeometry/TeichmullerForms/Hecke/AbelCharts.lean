import Gln.AnabelianGeometry.TeichmullerForms.Hecke.PeriodMaps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke
open SiegelZilberPink Filter Topology Matrix Metric
open scoped Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] {g h h' m m' : ℕ}

def IsRationalHom (τ : Pt h) (σ : Pt g) (α : Matrix (SymplecticIndex g) (SymplecticIndex h) ℚ) : Prop :=
  omL σ * α.map (Rat.cast : ℚ → ℂ) * omR τ = 0

def IsPowerQuotient (τ : Pt h) (σ : Pt g) : Prop :=
  ∀ a : SymplecticIndex g → ℂ, a ≠ 0 → ∃ α, IsRationalHom τ σ α ∧ a ᵥ* α.map (Rat.cast : ℚ → ℂ) ≠ 0

def IsCoveredBy (c : ℕ) (τ : Pt h) (z : Fin m → ℂ → Fin h → ℂ) (c' : ℕ) (τ' : Pt h')
    (z' : Fin m' → ℂ → Fin h' → ℂ) : Prop :=
  ∃ (α : Matrix (SymplecticIndex h) (SymplecticIndex h') ℚ) (M : Matrix (Fin h) (Fin h') ℂ),
    omL τ * α.map (Rat.cast : ℚ → ℂ) = M * omL τ' ∧
    (c : ℂ) • (τ - bar τ) = (c' : ℂ) • (M * (τ' - bar τ') * Mᴴ) ∧
    ∀ i, ∀ u ∈ ball (0 : ℂ) 2, ∃ j, ∃ v ∈ closedBall (0 : ℂ) 1, ∃ (n : SymplecticIndex h → ℚ) (k : ℂ), k ≠ 0 ∧
      z i u = M *ᵥ z' j v + omL τ *ᵥ (fun l => (n l : ℂ)) ∧ deriv (z i) u = k • M *ᵥ deriv (z' j) v

namespace PeriodMap

structure AbelChart (P : PeriodMap X g) where
  domain : Set X
  branch : X → Pt g
  dim : ℕ
  weight : ℕ
  count : ℕ
  τ : Pt g → Pt dim
  z : Fin (count + 1) → Pt g × ℂ → Fin dim → ℂ
  isOpen : IsOpen domain
  weight_pos : 0 < weight
  isBranch : ∀ y ∈ domain, P.IsBranch y branch
  mem : ∀ y ∈ domain, τ (branch y) ∈ siegel dim
  analyticAt_τ : ∀ y ∈ domain, AnalyticAt ℂ τ (branch y)
  analyticAt_z : ∀ y ∈ domain, ∀ i, ∀ u ∈ ball (0 : ℂ) 2, AnalyticAt ℂ (z i) (branch y, u)
  generates : ∀ y ∈ domain, ∀ i (c : Fin dim → ℂ),
    (∀ u ∈ ball (0 : ℂ) 2, c ⬝ᵥ deriv (fun u => z i (branch y, u)) u = 0) → c = 0
  endomorphism : ∀ y ∈ domain, HasImaginaryEndomorphism (τ (branch y))
  isPowerQuotient : ∀ y ∈ domain, IsPowerQuotient (τ (branch y)) (branch y)

structure IsAbelAtlas {P : PeriodMap X g} (𝒜 : Set P.AbelChart) (U : Set X) : Prop where
  exists_mem : ∀ x ∈ U, ∃ C ∈ 𝒜, x ∈ C.domain
  isCoveredBy : ∀ C ∈ 𝒜, ∀ C' ∈ 𝒜, ∀ y ∈ C.domain, y ∈ C'.domain →
    IsCoveredBy C.weight (C.τ (C.branch y)) (fun i u => C.z i (C.branch y, u))
      C'.weight (C'.τ (C'.branch y)) fun i u => C'.z i (C'.branch y, u)

end PeriodMap
end MainClauses.AnabelianReciprocity.Forms.Hecke
