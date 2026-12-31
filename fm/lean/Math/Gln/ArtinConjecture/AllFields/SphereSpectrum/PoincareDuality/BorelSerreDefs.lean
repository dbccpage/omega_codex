import Gln.ArtinConjecture.AllFields.Chains.LocallyFiniteFunctions.Basic
noncomputable section
namespace ArtinAllFields.SphereSpectrum.PoincareDuality₃
open Ch Ch.Fn
variable {K V k : Type} [Field K] {N : ℕ} [AddCommGroup V] [Module ℝ V] [Field k]

def HullContainsZero (s : List V) : Prop := (0 : V) ∈ convexHull ℝ {x | x ∈ s}

structure IsThom (θ : List V → k) : Prop where
  len : ∀ s, θ s ≠ 0 → s.length = Module.finrank ℝ V + 1
  hit : ∀ s, θ s ≠ 0 → HullContainsZero s
  closed : ∀ s, cob θ s = 0
  ne : ∀ β : List V → k, (∀ s, β s ≠ 0 → HullContainsZero s) → cob β ≠ θ

structure IsIdeal (ev : (Fin N → K) → V →ₗ[ℝ] ℝ) (b : SubspaceFlagVertex K N → V) : Prop where
  smul : ∀ (γ : GeneralLinearOver K N) v x, ev (γ.val.mulVec x) (b (γ • v)) = ev x (b v)
  nonneg : ∀ v x, 0 ≤ ev x (b v)
  ker : ∀ v, ∃ F : CoordSubspace K N, F ≠ ⊤ ∧ (∀ F' ∈ v.fl, F' ≠ ⊤ → F' ≤ F) ∧ (∀ x ∈ F, ev x (b v) = 0) ∧
    ∀ Λ : Submodule ℤ (Fin N → K), Λ.FG → ∃ c > 0, ∀ x ∈ Λ, x ∉ F → c ≤ ev x (b v)

def Meets {X : Set V} (b : SubspaceFlagVertex K N → V) (t : List X) (s : List (SubspaceFlagVertex K N)) : Prop := HullContainsZero (t.map (-·.1) ++ s.map b)

structure IsCone (X : Set V) (b : SubspaceFlagVertex K N → V) : Prop where
  cell : ∀ (t : List X) s, Meets b t s → t ≠ [] ∧ s ≠ [] ∧ ¬ (tits K N).bd s
  finite : ∀ Δ : Subgroup (GeneralLinearOver K N), IsNeat Δ → ∀ (t : List X) (s : List (SubspaceFlagVertex K N)), {γ | γ ∈ Δ ∧ Meets b t (s.map (γ • ·))}.Finite
  bounds : ∀ Δ : Subgroup (GeneralLinearOver K N), IsNeat Δ → ∀ (k M : Type) [Field k] [AddCommGroup M] [Module k M] (θ : List V → k), IsThom θ →
    ∀ h ∈ X, ∀ n (z : List (SubspaceFlagVertex K N) → M), Sup (tits K N) Δ (n + 1) z → (∀ t, del (tits K N) z t = 0) →
      ∑ᶠ s : List (SubspaceFlagVertex K N), θ (-h :: s.map b) • z s = 0 → ∃ w, Sup (tits K N) Δ (n + 2) w ∧ ∀ t, z t = del (tits K N) w t

end ArtinAllFields.SphereSpectrum.PoincareDuality₃
