import Gln.GaussianModel.AllRanks.Variety.Statement
import Gln.GaussianModel.AllRanks.Families.Defs

noncomputable section
namespace Grand
open GaussianFoundations.Laurent QuaternionForms Set Filter Variety
open GaussianFoundations.TestsBoundedBy (even odd)

variable {K E : Type} [OpField K] [AddCommGroup E] [Module ℚ E]

structure Thick (X : Pads K E) (V : Blocks) {s : ℕ} (τ : Fin s → E × V.Lat) (χ : Chow (E × V.Lat) →ₗ[ℝ] ℝ) where
  K' : Type
  [field : OpField K']
  j : K →ₒ K'
  ρ : X.Lim →+* K'
  S : Set GaussianFoundations.Site
  ambient : IsAmbient j (ρ.comp (UltraPower.diag late).toRingHom) S
  y : V.K →+* K'
  lies_y (r) : Lies S (y r)
  commute (a r) : Commute (ρ a) (y r)
  c : MvPolynomial (Fin s) ℚ →+* K'
  c_X (i) : c (.X i) = ρ (X.unit (τ i).1) * y (V.unit (τ i).2)
  isUnit_c {p} : p ≠ 0 → IsUnit (c p)
  diffuse : ∀ ε > 0, ∃ δ > 0, ∀ᶠ N in X.sections 0, ∀ (μ : ℝ) (d n : ℕ), 1 ∈ N → 1 ≤ μ → 1 - δ ≤ excess K μ N ∅ → 0 < n → n ≤ δ * (μ * (d + 1) ^ s) →
    ∃ g : Fin n → 𝔖, (∀ k t, g k (even t) = even t) ∧ (1 - ε) * n ≤ (Rk (.span K'ᵐᵒᵖ
      ((fun (f : X.F × (Fin s → ℕ)) k => g k • (ρ (UltraPower.diag late f.1) * c (∏ i, .X i ^ f.2 i))) '' N ×ˢ {w | ∀ i, w i ≤ d})) ⊥).toReal
  M : (Val (E × V.Lat) → ℝ) → Submodule K'ᵐᵒᵖ (ℕ → K')
  exact : ExactFrom M 0
  generators {P} : IsPolytope P → ∃ t : Finset (ℕ → K'), .span K'ᵐᵒᵖ t = M P ∧ ∀ ξ ∈ t, Lies S ξ
  smul_mem {Δ P Q a m ξ} : IsPolytope Δ → IsPolytope P → IsPolytope Q → (∀ (G : Val E) (w : Val V.Lat), Δ G + w m + P (G.coprod w) ≤ Q (G.coprod w)) →
    a ∈ X.𝒜 Δ → ξ ∈ M P → (ρ a * y (V.unit m)) • ξ ∈ M Q
  c_mem {P ξ} (i) : IsPolytope P → ξ ∈ M P → c (.X i) • ξ ∈ M P
  rank {P} : IsPolytope P → (Rk (M P) ⊥).toReal = χ (Chow.ch P)
  injective {P} : IsPolytope P → ∃ m, ∀ ξ ∈ M P, (∀ k < m, ξ k = 0) → ξ = 0

attribute [instance] Thick.field

end Grand
