import Gln.AnabelianGeometry.ReciprocityLaw.Curves

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP
open CategoryTheory AlgebraicGeometry NumberField Filter SectionsAndComplements AnabelianReciprocityLaw

variable (p : ℕ)

def IsProSurfaceGroup (g : ℕ) (P : Type) [Group P] [TopologicalSpace P] : Prop :=
  (∀ N : OpenNormalSubgroup P, IsPGroup p (P ⧸ N.toSubgroup)) ∧
    ∃ a b : Fin g → P, surfaceWord a b ![] = 1 ∧
      ∀ (Q : Type) [Group Q] [Finite Q] (a' b' : Fin g → Q), IsPGroup p Q →
        surfaceWord a' b' ![] = 1 → ∃! f : P →* Q, IsLocallyConstant f ∧ f ∘ a = a' ∧ f ∘ b = b'

variable {K : Type} [Field K] (X : Extension K)

def IsCurveAlong {k : Type} [Field k] [Algebra K k]
    (θ : AlgebraicClosure K →ₐ[K] AlgebraicClosure k) : Prop :=
  ∃ C : Over (Spec (.of k)), SmoothOfRelativeDimension 1 C.hom ∧ IsProper C.hom ∧
    GeometricallyConnected C.hom ∧
    ∃ (ξ : GeomPoint C) (f : EtaleFundamentalGroup ξ →ₜ* X.E) (D : Subgroup (EtaleFundamentalGroup ξ)),
      (∀ (γ : EtaleFundamentalGroup ξ) σ, Above γ σ → ∀ y, θ (X.proj (f γ) y) = σ (θ y)) ∧
      (∀ γ, γ ∈ D ↔ Above γ 1) ∧ f '' D = X.Δ ∧
      ∀ γ : D, f γ = 1 ↔ ∀ N : OpenNormalSubgroup D, IsPGroup p (D ⧸ N.toSubgroup) → γ ∈ N

def IsCurve : Prop := IsCurveAlong p X (AlgHom.id K (AlgebraicClosure K))

variable [NumberField K]

def IsUnramifiedAt (v : Place K) : Prop :=
  ∀ e : X.E, IsInertia v (X.proj e) → ∃ d ∈ X.Δ, ∀ x ∈ X.Δ, e * x * e⁻¹ = d * x * d⁻¹

def IsGeometric : Prop :=
  (∀ᶠ v in cofinite, IsUnramifiedAt X v) ∧ ∀ v : Place K, (p : 𝓞 K) ∈ v.asIdeal →
    ∃ θ : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K), IsCurveAlong p X θ

def ProPLaw : Prop :=
  ∀ (p g : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K), p.Prime → p ≠ 2 → 2 ≤ g →
    IsProSurfaceGroup p g X.Δ → IsGeometric p X → IsCurve p X

def CurvesAreGeometric : Prop :=
  ∀ (p g : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K), p.Prime → 2 ≤ g →
    IsProSurfaceGroup p g X.Δ → IsCurve p X → IsGeometric p X

end MainClauses.AnabelianReciprocity.ProP
