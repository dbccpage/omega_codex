import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.Statements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Schemes
open CategoryTheory AlgebraicGeometry Opposite

section
variable {k : Type} [Field k] (C : Over (Spec (.of k))) (D : FieldCurve k)

structure IsSmoothCurve : Prop where
  smooth : SmoothOfRelativeDimension 1 C.hom
  separated : IsSeparated C.hom
  quasiCompact : QuasiCompact C.hom
  connected : GeometricallyConnected C.hom

structure GenericPoint where
  η : Spec (.of D.F) ⟶ C.left
  comp_hom : η ≫ C.hom = Spec.map (CommRingCat.ofHom (algebraMap k D.F))
  isPreimmersion : IsPreimmersion η
  isDominant : IsDominant η
  notMem_cusps : ∀ v : ValuationSubring D.F, v ≠ ⊤ → (∀ c, algebraMap k D.F c ∈ v) →
    (v ∉ D.cusps ↔ ∃ g, Spec.map (CommRingCat.ofHom v.subtype) ≫ g = η)

variable {C D} (G : GenericPoint C D)

def GenericPoint.fibre : SectionsAndComplements.Cover C ⥤ Type :=
  ObjectProperty.ι _ ⋙
    coyoneda.obj (op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap D.F D.Ω)) ≫ G.η)))

structure Comparison (ξ : SectionsAndComplements.GeomPoint C) where
  ι : AlgebraicClosure k →ₐ[k] D.Ω
  path : G.fibre ≅ SectionsAndComplements.fibre ξ
  φ : (D.Ω ≃ₐ[D.F] D.Ω) →* SectionsAndComplements.EtaleFundamentalGroup ξ
  φ_apply : ∀ (s : D.Ω ≃ₐ[D.F] D.Ω) (Y : SectionsAndComplements.Cover C) (y y' : G.fibre.obj Y),
    CommaMorphism.left y' = Spec.map (CommRingCat.ofHom (s : D.Ω →+* D.Ω)) ≫ CommaMorphism.left y →
      (φ s).hom.app Y (path.hom.app Y y) = path.hom.app Y y'
  continuous : Continuous φ
  surjective : Function.Surjective φ
  ker : φ.ker = D.kernel
  above_iff : ∀ s σ, SectionsAndComplements.Above (φ s) σ ↔ ∀ y, s (ι y) = ι (σ y)

end

def FieldOfCurve : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (C : Over (Spec (.of k))), IsSmoothCurve C →
    ∃ D : FieldCurve k, Nonempty (GenericPoint C D)

def CurveOfField : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (D : FieldCurve k),
    ∃ C : Over (Spec (.of k)), IsSmoothCurve C ∧ Nonempty (GenericPoint C D)

def ComparisonExists : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (C : Over (Spec (.of k))) (D : FieldCurve k)
    (G : GenericPoint C D), IsSmoothCurve C →
    Nonempty (SectionsAndComplements.GeomPoint C) ∧ ∀ ξ, Nonempty (Comparison G ξ)

def CuspidalInertiaEq : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (C : Over (Spec (.of k))) (D : FieldCurve k)
    (G : GenericPoint C D) (ξ : SectionsAndComplements.GeomPoint C) (P : Comparison G ξ), IsSmoothCurve C →
    cuspidalInertia ξ = {I | ∃ V ∈ D.places, V.comap (algebraMap D.F D.Ω) ∈ D.cusps ∧
      I = P.φ '' D.inertia V}

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Schemes
