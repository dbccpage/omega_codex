import Gln.AnabelianGeometry.SectionConjecture.Statement.Schemes

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements
open CategoryTheory AlgebraicGeometry Opposite Cardinal

variable {K : Type} [Field K]

section generic
variable (X : Over (Spec (.of K))) [IsIntegral X.left]

def Fld : Type := X.left.functionField
instance instFieldFld : Field (Fld X) := inferInstanceAs (Field X.left.functionField)

def generic : Spec (.of (Fld X)) ⟶ X.left := X.left.fromSpecStalk (genericPoint X.left)
instance instAlgebraFld : Algebra K (Fld X) := (Spec.preimage (generic X ≫ X.hom)).hom.toAlgebra

def genericBar : Spec (.of (AlgebraicClosure (Fld X))) ⟶ X.left :=
  Spec.map (CommRingCat.ofHom (algebraMap (Fld X) _)) ≫ generic X

def genericFibre : Cover X ⥤ Type := ObjectProperty.ι _ ⋙ coyoneda.obj (op (Over.mk (genericBar X)))
end generic

def IsCentre {Ω : Type} [Field Ω] {Z : Scheme.{0}} (η : Spec (.of Ω) ⟶ Z) (w : ValuationSubring Ω) (z : Z) : Prop :=
  ∃ c : Spec (.of w) ⟶ Z, Spec.map (CommRingCat.ofHom w.subtype) ≫ c = η ∧ c (IsLocalRing.closedPoint w) = z

def RatPoint.point {X : Over (Spec (.of K))} (x : RatPoint X) : X.left := x.left (IsLocalRing.closedPoint K)

section openCurves
variable {U X : Over (Spec (.of K))} [IsIntegral U.left] (j : U ⟶ X) {ξ : GeomPoint U}

def IsImage (p : genericFibre U ≅ fibre ξ) (g : Gal (Fld U)) (γ : EtaleFundamentalGroup ξ) : Prop :=
  ∀ (Y : Cover U) (y y' : (genericFibre U).obj Y),
    CommaMorphism.left y' = spec g ≫ CommaMorphism.left y → γ.hom.app Y (p.hom.app Y y) = p.hom.app Y y'

def IsDecomposition (z : X.left) (D : Subgroup (EtaleFundamentalGroup ξ)) : Prop :=
  ∃ (p : genericFibre U ≅ fibre ξ) (w : ValuationSubring (AlgebraicClosure (Fld U))), IsCentre (genericBar U ≫ j.left) w z ∧
    ∀ γ, γ ∈ D ↔ ∃ g ∈ w.decompositionSubgroup (Fld U), IsImage p g γ

def Section.IsInDecompositionGroupAt (s : Section ξ) (z : X.left) : Prop := ∃ D, IsDecomposition j z D ∧ ∀ σ, s.toHom σ ∈ D

def Section.IsCuspidal (s : Section ξ) : Prop := ∃ z ∉ Set.range j.left, s.IsInDecompositionGroupAt j z

def RatCusp : Type := {c : RatPoint X // c.point ∉ Set.range j.left}

def cuspDegree : Cardinal := #{ζ : GeomPoint X // ∀ ξ : GeomPoint U, ξ ≫ j ≠ ζ}

structure OpenConclusion : Prop where
  basePoint : Nonempty (GeomPoint U)
  projection (ξ : GeomPoint U) : ∃ pr : EtaleFundamentalGroup ξ →ₜ* Gal K, Function.Surjective pr ∧ ∀ γ σ, pr γ = σ ↔ Above γ σ
  equivalence (ξ : GeomPoint U) : Equivalence (Section.IsGeometricallyConjugate (ξ := ξ))
  decomposition (ξ : GeomPoint U) (s : Section ξ) : ∃ (x : RatPoint X) (D : Subgroup (EtaleFundamentalGroup ξ)), ∀ (z : X.left) (D' : Subgroup (EtaleFundamentalGroup ξ)),
    (IsClosed {z} ∧ IsDecomposition j z D' ∧ ∀ σ, s.toHom σ ∈ D') ↔ z = x.point ∧ D' = D
  interior (ξ : GeomPoint U) (s : Section ξ) (x : RatPoint U) : s.IsInDecompositionGroupAt j (j.left x.point) ↔ s.IsSectionOfPoint x
  dichotomy (ξ : GeomPoint U) (s : Section ξ) :
    ((∃! x : RatPoint U, s.IsSectionOfPoint x) ∧ ¬ s.IsCuspidal j) ∨ ((∃! c : RatCusp j, s.IsInDecompositionGroupAt j c.1.point) ∧ ∀ x : RatPoint U, ¬ s.IsSectionOfPoint x)
  bijection (ξ : GeomPoint U) : ∃ e : RatPoint U ↪ Quot (Section.IsGeometricallyConjugate (ξ := ξ)),
    (∀ x s, e x = Quot.mk _ s ↔ s.IsSectionOfPoint x) ∧ ∀ s, Quot.mk _ s ∈ Set.range e ↔ ¬ s.IsCuspidal j
  cuspidal (ξ : GeomPoint U) (c : RatCusp j) : ∃ s : Section ξ, s.IsInDecompositionGroupAt j c.1.point
end openCurves

def OpenConjecture : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (U X : Over (Spec (.of K))) (j : U ⟶ X) [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] [IsOpenImmersion j.left] [IsIntegral U.left], 2 < 2 * genus X + cuspDegree j → OpenConclusion j

section birational
variable {X : Over (Spec (.of K))} [IsIntegral X.left] (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure (Fld X))

structure BirationalSection where
  toHom : Gal K →ₜ* Gal (Fld X)
  above (σ : Gal K) (a : AlgebraicClosure K) : toHom σ (ι a) = ι (σ a)

structure BirationalConclusion : Prop where
  projection : ∃ pr : Gal (Fld X) →ₜ* Gal K, Function.Surjective pr ∧ ∀ g a, g (ι a) = ι (pr g a)
  decomposition (s : BirationalSection ι) : ∃ (x : RatPoint X) (w : ValuationSubring _), ∀ (z : X.left) (w' : ValuationSubring _),
    (IsClosed {z} ∧ IsCentre (genericBar X) w' z ∧ ∀ σ, s.toHom σ ∈ w'.decompositionSubgroup (Fld X)) ↔ z = x.point ∧ w' = w
  existence (x : RatPoint X) : ∃ (s : BirationalSection ι) (w : ValuationSubring _),
    IsCentre (genericBar X) w x.point ∧ ∀ σ, s.toHom σ ∈ w.decompositionSubgroup (Fld X)
end birational

def BirationalConjecture : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Over (Spec (.of K))) [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] [IsIntegral X.left] (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure (Fld X)), BirationalConclusion ι

end SectionsAndComplements
