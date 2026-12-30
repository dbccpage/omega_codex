import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.GeometricStatements
import Gln.AnabelianGeometry.ProPReciprocityLaw.Statement
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Motives
open Filter Topology Matrix AnabelianReciprocityLaw AnabelianReciprocityLaw.DeRham

variable {p : ℕ} [Fact p.Prime]

structure IsHomologyBasis {P : Type} [Group P] [TopologicalSpace P] (U : Subgroup P) {N : ℕ}
    (h : P → Fin N → ℚ_[p]) : Prop where
  continuousOn : ContinuousOn h U
  map_mul : ∀ x ∈ U, ∀ y ∈ U, h (x * y) = h x + h y
  existsUnique : ∀ f : P → ℚ_[p], ContinuousOn f U → (∀ x ∈ U, ∀ y ∈ U, f (x * y) = f x + f y) →
    ∃! c, ∀ x ∈ U, f x = c ⬝ᵥ h x

def IsLevelRep {N : ℕ} (τ : LocalRep p N) : Prop :=
  ∃ (g : ℕ) (P : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : IsTopologicalGroup P)
    (_ : CompactSpace P) (_ : T2Space P) (_ : TotallyDisconnectedSpace P)
    (C : Curve p (PadicAlgCl p) P) (U : OpenSubgroup P) (h : P → Fin N → ℚ_[p]),
    IsProSurfaceGroup p g P ∧ IsHomologyBasis U.toSubgroup h ∧
      ∀ᶠ σ : LocalGroup p in 𝓝 1, ∀ x ∈ U, h (C.aut σ.toRingEquiv x) = τ σ *ᵥ h x

def LevelsAreDeRham (B : DeRhamRing p) : Prop :=
  ∀ (N : ℕ) (τ : LocalRep p N), IsLevelRep τ → B.IsDeRham τ

variable (p)

def LevelsAreCurves : Prop := ∀ (N : ℕ) (τ : LocalRep p N), IsLevelRep τ → IsCurveRep N τ

end MainClauses.AnabelianReciprocity.ProP.Motives
