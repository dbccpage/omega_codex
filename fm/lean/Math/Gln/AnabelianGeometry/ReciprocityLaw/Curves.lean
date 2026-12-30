import Gln.AnabelianGeometry.SectionConjecture.Statement.Schemes
import Gln.AnabelianGeometry.ReciprocityLaw.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open CategoryTheory AlgebraicGeometry Opposite SectionsAndComplements

section cusps
variable {k : Type} [Field k] {C : Over (Spec (.of k))}

def pointOver (x : C.left) : Spec (.of (AlgebraicClosure (C.left.residueField x))) ⟶ C.left :=
  Spec.map (CommRingCat.ofHom (algebraMap (C.left.residueField x) _)) ≫
    C.left.fromSpecResidueField x

def fibreOver (x : C.left) : SectionsAndComplements.Cover C ⥤ Type :=
  ObjectProperty.ι _ ⋙ coyoneda.obj (op (Over.mk (pointOver x)))

def IsCusp (x : C.left) (V : ValuationSubring (AlgebraicClosure (C.left.residueField x))) : Prop :=
  (∃ g, Spec.map (CommRingCat.ofHom V.subtype) ≫ g = pointOver x ≫ C.hom) ∧
    ¬ ∃ g, Spec.map (CommRingCat.ofHom V.subtype) ≫ g = pointOver x

def cuspidalInertia (ξ : GeomPoint C) : Set (Set (EtaleFundamentalGroup ξ)) :=
  {I | ∃ x V, IsCusp x V ∧ ∃ p : fibreOver x ≅ fibre ξ,
    I = {γ | ∃ s : SectionsAndComplements.Gal (C.left.residueField x), (∀ a ∈ V, V.valuation (s a - a) < 1) ∧
      ∀ (Y : SectionsAndComplements.Cover C) (y y' : (fibreOver x).obj Y),
        CommaMorphism.left y' = spec s ≫ CommaMorphism.left y →
          γ.hom.app Y (p.hom.app Y y) = p.hom.app Y y'}}

end cusps

namespace Extension
variable {K : Type} [Field K] (X : Extension K)

def IsCurveOver (k : Type) [Field k] [Algebra K k] : Prop :=
  ∃ C : Over (Spec (.of k)), SmoothOfRelativeDimension 1 C.hom ∧ IsSeparated C.hom ∧
    QuasiCompact C.hom ∧ GeometricallyConnected C.hom ∧
    ∃ (ξ : GeomPoint C) (θ : AlgebraicClosure K →ₐ[K] AlgebraicClosure k) (f : EtaleFundamentalGroup ξ →ₜ* X.E),
      (∀ (γ : EtaleFundamentalGroup ξ) σ, Above γ σ → ∀ y, θ (X.proj (f γ) y) = σ (θ y)) ∧
      Set.BijOn f {γ : EtaleFundamentalGroup ξ | Above γ 1} X.Δ ∧
      SetLike.coe '' X.cuspGroups = Set.image f '' cuspidalInertia ξ

def IsCurve : Prop :=
  ∃ C : Over (Spec (.of K)), SmoothOfRelativeDimension 1 C.hom ∧ IsSeparated C.hom ∧
    QuasiCompact C.hom ∧ GeometricallyConnected C.hom ∧
    ∃ (ξ : GeomPoint C) (f : EtaleFundamentalGroup ξ ≃ₜ* X.E), (∀ γ : EtaleFundamentalGroup ξ, Above γ (X.proj (f γ))) ∧
      SetLike.coe '' X.cuspGroups = Set.image f '' cuspidalInertia ξ

end Extension
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
