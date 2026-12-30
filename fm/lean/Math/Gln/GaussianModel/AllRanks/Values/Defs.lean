import Gln.GaussianModel.AllRanks.Ball.Laplacian
import Gln.GaussianModel.AllRanks.Ball.Radii
import Gln.GaussianModel.AllRanks.Chain.Radii

noncomputable section

namespace Grand.Value
open MeasureTheory Filter Topology Set Pointwise
open Ball (IsProfile Laplacian)

variable {n : ℕ}

def corr (ψ β : (Fin n → 𝔸) → ℝ) (x : Fin n → 𝔸) : ℝ := ∫ u, ψ (u + x) * β u

structure IsBump (ψ : (Fin n → 𝔸) → ℝ) : Prop extends IsProfile ψ where
  mass : ∫ u, ψ u = 1
  test : Test.IsTest ψ

variable (n) in
structure Triple where
  (ψ ψ' β : (Fin n → 𝔸) → ℝ)
  hψ : IsBump ψ
  hψ' : IsBump ψ'
  hβ : IsBump β
  disjoint : Disjoint (tsupport ψ) (tsupport ψ')

def Triple.τ (d : Triple n) : (Fin n → 𝔸) → ℝ := corr d.ψ d.β - corr d.ψ' d.β

def Triple.poles (d : Triple n) : Set (Fin n → 𝔸) := (tsupport d.ψ ∪ tsupport d.ψ') - tsupport d.β

variable (n) in
structure Linked extends Triple n where
  first : Triple n
  ψ_eq : ψ = corr first.ψ first.β
  ψ'_eq : ψ' = corr first.ψ' first.β
  div : Test (Fin n) ℝ
  div_eq : ⇑div = toTriple.τ

structure IsOrder (G : Test (Fin n) ℝ →ₗ[ℝ] ℝ) : Prop where
  bound {N : ℕ} : N ≠ 0 → ∃ k C, ∀ φ : Test (Fin n) ℝ, φ.level ∣ N → |G φ| ≤ C * φ.seminorm k
  shrink (φ : Exponent n) : G (Chain.shrink 2 φ.val) = G φ.val

variable {A X : Type} [AddCommGroup A] [Module ℚ A] [TopologicalSpace X] [CompactSpace X] (L : Laplacian n A X)

structure HasPoles (Z : Set (Fin n → 𝔸)) (W : ℕ → C(X, ℝ)) : Prop where
  mem (k) : W k ∈ L.D
  mono : Monotone W
  bound : ∃ C, ∀ k, ‖L.Δ (W k)‖ ≤ C
  cauchy {x} : (∀ z ∈ Z, L.shift (L.tor z) L.zero ≠ x) → ∃ α, IsProfile α ∧ 0 < α 0 ∧
    ∀ ε > 0, ∃ k, ∀ᶠ y in 𝓝 x, ∀ m, ∫ u, α u * (W m - W k) (L.shift (L.tor u) y) ≤ ε

structure IsQuotient (d : Triple n) (W W' : ℕ → C(X, ℝ)) : Prop where
  zeros : HasPoles L d.poles W
  poles : HasPoles L d.poles W'
  tendsto (g : C(X, ℝ)) : Tendsto (fun k => L.Δ (W k - W' k) g) atTop (𝓝 (∫ u, d.τ u * g (L.shift (L.tor u) L.zero)))

def Linked.Holds (d : Linked n) (G : Test (Fin n) ℝ →ₗ[ℝ] ℝ) : Prop := ∃ W W' c, IsQuotient L d.toTriple W W' ∧
  ∀ᵐ u, u ∉ d.poles → Tendsto (fun k => (W k - W' k) (L.shift (L.tor u) L.zero)) atTop (𝓝 (G (Test.translate (-u) d.div) + c))

end Grand.Value
