import Gln.ZilberPink.Siegel.SizeStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke
open SiegelZilberPink Filter Topology Matrix Metric
open scoped Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] {g g₁ : ℕ}

def IsImmersionAt (τ : X → Pt g) (x : X) : Prop :=
  ∃ r : Pt g → X, ∀ᶠ y in 𝓝 x,
    ContinuousAt τ y ∧ r (τ y) = y ∧ ContinuousAt r (τ y) ∧ AnalyticAt ℂ (τ ∘ r) (τ y)

variable (X g) in
structure PeriodMap where
  Γ : Subgroup (Sp g)
  periods : X → Set (Pt g)
  free : ∀ x, ∀ γ ∈ Γ, ∀ τ ∈ periods x, act γ.1 τ = τ → γ = 1
  orbit : ∀ x, ∃ τ ∈ siegel g, periods x = orb Γ {τ}
  immersion : ∀ x, ∃ τ : X → Pt g, (∀ᶠ y in 𝓝 x, τ y ∈ periods y) ∧ IsImmersionAt τ x

namespace PeriodMap
variable (P : PeriodMap X g)

def IsBranch (x : X) (τ : X → Pt g) : Prop := (∀ᶠ y in 𝓝 x, τ y ∈ P.periods y) ∧ IsImmersionAt τ x

def HolomorphicAt (f : X → ℂ) (x : X) : Prop :=
  ∃ τ F, P.IsBranch x τ ∧ AnalyticAt ℂ F (τ x) ∧ f =ᶠ[𝓝 x] F ∘ τ

def IsLine (φ : ℂ → X) : Prop :=
  ContinuousAt φ 0 ∧ ∃ τ ∈ siegel g, ∃ B : Pt g, B.IsSymm ∧ ∀ᶠ s in 𝓝 (0 : ℂ), siegelChartInverse τ (s • B) ∈ P.periods (φ s)

end PeriodMap

def HasBlock (e : Fin g₁ ↪ Fin g) (τ : Pt g) : Prop := ∀ i, ∀ j ∉ Set.range e, τ (e i) j = 0

def IsExtremal (T : ℂ → Pt g) (a : SymplecticIndex g → ℂ) : Prop :=
  ∀ s ∈ ball (0 : ℂ) 1, (a + s • star a) ᵥ* omR (T s) = 0

def HasImaginaryEndomorphism (τ : Pt g) : Prop :=
  ∃ A : Mat g ℚ, cx τ * toR A = toR A * cx τ ∧ ∀ t : ℝ, (toR A - t • 1).det ≠ 0

def BoundedContact : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (g : ℕ) (P : PeriodMap X g) (f : X → ℂ) (x : X),
    P.HolomorphicAt f x → ∃ N : ℕ, ∀ᶠ y in 𝓝 x, ∀ φ, P.IsLine φ → φ 0 = y →
      (f ∘ φ) =O[𝓝 0] (fun s : ℂ => s ^ N) → f ∘ φ =ᶠ[𝓝 0] 0

def CompactLift : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (g : ℕ) (P : PeriodMap X g) (U : Set X),
    (∀ x, ∃ S : Set (X → ℂ), S.Finite ∧ (∀ f ∈ S, P.HolomorphicAt f x) ∧
      ∀ᶠ y in 𝓝 x, y ∈ U ↔ ∃ f ∈ S, f y ≠ 0) →
    (∀ φ, P.IsLine φ → φ 0 ∉ U → ∀ᶠ s in 𝓝 0, φ s ∉ U) →
    ∀ 𝔩 τ, Nor 𝔩 τ → (∀ᶠ σ in 𝓝[ws 𝔩 τ] τ, ∃ x ∈ U, σ ∈ orb ⊤ (P.periods x)) →
      ∃ (𝔩' : Lie g) (τ' : Pt g) (K : Set X) (φ : Pt g → X), Nor 𝔩' τ' ∧ md 𝔩' τ' = md 𝔩 τ ∧
        IsCompact K ∧ K ⊆ U ∧ ContinuousOn φ (ws 𝔩' τ') ∧ ∀ σ ∈ ws 𝔩' τ', φ σ ∈ K ∧ σ ∈ P.periods (φ σ)

def GeodesicDisc : Prop :=
  ∀ (g g₁ : ℕ) (e : Fin g₁ ↪ Fin g) (𝔩 : Lie g) (τ : Pt g), Nor 𝔩 τ → 0 < md 𝔩 τ →
    (∀ σ ∈ ws 𝔩 τ, HasBlock e σ) → ∃ T : ℂ → Pt g, AnalyticOnNhd ℂ T (ball 0 1) ∧
      Set.MapsTo T (ball 0 1) (ws 𝔩 τ) ∧ Set.InjOn T (ball 0 1) ∧
      ((∀ s ∈ ball (0 : ℂ) 1, (T s).submatrix e e = τ.submatrix e e) ∨
        ∃ a ≠ 0, IsExtremal (fun s => (T s).submatrix e e) a)

end MainClauses.AnabelianReciprocity.Forms.Hecke
