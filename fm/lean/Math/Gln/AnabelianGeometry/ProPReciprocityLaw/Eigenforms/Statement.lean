import Gln.AnabelianGeometry.ProPReciprocityLaw.Statement
import Gln.AnabelianGeometry.ReciprocityLaw.Statement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP
open CategoryTheory AlgebraicGeometry SectionsAndComplements AnabelianReciprocityLaw

variable (p : ℕ) {K : Type} [Field K] (X : Extension K)

def IsGroupOf (C : Over (Spec (.of K))) : Prop :=
  SmoothOfRelativeDimension 1 C.hom ∧ IsProper C.hom ∧ GeometricallyConnected C.hom ∧
    ∃ (ξ : GeomPoint C) (f : EtaleFundamentalGroup ξ →ₜ* X.E) (D : Subgroup (EtaleFundamentalGroup ξ)),
      (∀ (γ : EtaleFundamentalGroup ξ) σ, Above γ σ → ∀ y, X.proj (f γ) y = σ y) ∧
      (∀ γ, γ ∈ D ↔ Above γ 1) ∧ f '' D = X.Δ ∧
      ∀ γ : D, f γ = 1 ↔ ∀ N : OpenNormalSubgroup D, IsPGroup p (D ⧸ N.toSubgroup) → γ ∈ N

variable [Fact p.Prime] [NumberField K]

def HasWeilLayers : Prop := ∀ (Y : X.Level) (V : Y.Layer p), HasWeilNumbers V.ρ

def HasAutomorphicLayers : Prop := ∀ (Y : X.Level) (V : Y.Layer p), IsAutomorphic V.ρ

def ProPReciprocity : Prop :=
  ∀ (p g : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (X : Extension K), p ≠ 2 → 2 ≤ g →
    IsProSurfaceGroup p g X.Δ → X.cuspGroups = ∅ →
    (IsCurve p X ↔ HasWeilLayers p X) ∧ (IsCurve p X ↔ HasAutomorphicLayers p X)

def CurveIsUnique : Prop :=
  ∀ (p g : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (X : Extension K)
    (C C' : Over (Spec (.of K))), p ≠ 2 → 2 ≤ g → IsProSurfaceGroup p g X.Δ →
    IsGroupOf p X C → IsGroupOf p X C' → Nonempty (C ≅ C')

end MainClauses.AnabelianReciprocity.ProP
