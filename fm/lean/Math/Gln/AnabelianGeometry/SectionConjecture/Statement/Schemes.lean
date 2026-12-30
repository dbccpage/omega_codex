import Mathlib

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements
open CategoryTheory AlgebraicGeometry Opposite

variable {K : Type} [Field K]

variable (K) in
abbrev Gal := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K

section genus
variable (X : Over (Spec (.of K)))

def Fn (U : X.left.Opens) : Type := Γ(X.left, U)
instance instCommRingFn (U : X.left.Opens) : CommRing (Fn X U) := inferInstanceAs (CommRing Γ(X.left, U))
instance instAlgebraFn (U : X.left.Opens) : Algebra K (Fn X U) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ X.hom.appLE ⊤ U le_top).hom.toAlgebra

def res {U V : X.left.Opens} (h : V ≤ U) : Fn X U →ₐ[K] Fn X V :=
  { (X.left.presheaf.map (homOfLE h).op).hom with
    commutes' := fun a => congr($(X.hom.appLE_map (le_top : U ≤ X.hom ⁻¹ᵁ ⊤) (homOfLE h).op) ((Scheme.ΓSpecIso (.of K)).inv a)) }

def resForm {U V : X.left.Opens} (h : V ≤ U) : Ω[Fn X U⁄K] →ₗ[K] Ω[Fn X V⁄K] :=
  letI := (res X h).toAlgebra
  haveI : IsScalarTower K (Fn X U) (Fn X V) := .of_algHom (res X h)
  (KaehlerDifferential.map K K (Fn X U) (Fn X V)).restrictScalars K

def forms : Submodule K (∀ U : X.left.affineOpens, Ω[Fn X U⁄K]) where
  carrier := {ω | ∀ (U V : X.left.affineOpens) (h : V.1 ≤ U.1), resForm X h (ω U) = ω V}
  zero_mem' _ _ _ := map_zero _
  add_mem' ha hb U V h := by rw [Pi.add_apply, map_add, ha, hb, Pi.add_apply]
  smul_mem' c _ ha U V h := by rw [Pi.smul_apply, map_smul, ha, Pi.smul_apply]

def genus : Cardinal := Module.rank K (forms X)
end genus

section fundamentalGroup
variable (X : Over (Spec (.of K)))

abbrev Cover := ObjectProperty.FullSubcategory fun Y : Over X.left => IsFinite Y.hom ∧ Etale Y.hom

abbrev GeomPoint := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) ⟶ X
abbrev RatPoint := Over.mk (𝟙 (Spec (.of K))) ⟶ X

variable {X}
def fibre (ξ : GeomPoint X) : Cover X ⥤ Type := ObjectProperty.ι _ ⋙ coyoneda.obj (op (Over.mk ξ.left))

def pt {ξ : GeomPoint X} {Y : Cover X} (y : (fibre ξ).obj Y) : Spec (.of (AlgebraicClosure K)) ⟶ Y.obj.left :=
  CommaMorphism.left y

def spec (σ : Gal K) : Spec (.of (AlgebraicClosure K)) ⟶ Spec (.of (AlgebraicClosure K)) :=
  Spec.map (CommRingCat.ofHom (σ : AlgebraicClosure K →+* AlgebraicClosure K))

def Above {ξ ξ' : GeomPoint X} (p : fibre ξ ≅ fibre ξ') (σ : Gal K) : Prop :=
  ∀ (Y : Cover X) (y : (fibre ξ).obj Y) (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] (c : Y.obj.left ⟶ Spec (.of L)),
    c ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) = Y.obj.hom ≫ X.hom → pt (p.hom.app Y y) ≫ c = spec σ ≫ pt y ≫ c

abbrev EtaleFundamentalGroup (ξ : GeomPoint X) := Aut (fibre ξ)

instance instTopologicalSpacePi1 (ξ : GeomPoint X) : TopologicalSpace (EtaleFundamentalGroup ξ) :=
  ⨅ (Y : Cover X) (y : (fibre ξ).obj Y), .induced (fun γ => γ.hom.app Y y) ⊥

structure Section (ξ : GeomPoint X) where
  toHom : Gal K →ₜ* EtaleFundamentalGroup ξ
  above (σ : Gal K) : Above (toHom σ) σ

def Section.IsGeometricallyConjugate {ξ : GeomPoint X} (s t : Section ξ) : Prop :=
  ∃ δ : EtaleFundamentalGroup ξ, Above δ 1 ∧ ∀ σ, t.toHom σ = δ * s.toHom σ * δ⁻¹

def RatPoint.geometricPoint₂ (x : RatPoint X) : GeomPoint X :=
  Over.homMk (V := Over.mk (𝟙 _)) (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) (Category.comp_id _) ≫ x

def RatPoint.act (x : RatPoint X) (σ : Gal K) {Y : Cover X} (y : (fibre x.geometricPoint₂).obj Y) : (fibre x.geometricPoint₂).obj Y :=
  Over.homMk (U := Over.mk x.geometricPoint₂.left) (V := Over.mk x.geometricPoint₂.left) (spec σ) (by
    change spec σ ≫ Spec.map _ ≫ x.left = Spec.map _ ≫ x.left
    rw [← Category.assoc, spec, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 3
    exact RingHom.ext σ.commutes) ≫ y

def Section.IsSectionOfPoint {ξ : GeomPoint X} (s : Section ξ) (x : RatPoint X) : Prop :=
  ∃ p : fibre x.geometricPoint₂ ≅ fibre ξ, Above p 1 ∧
    ∀ (σ : Gal K) (Y : Cover X) (y : (fibre x.geometricPoint₂).obj Y), (s.toHom σ).hom.app Y (p.hom.app Y y) = p.hom.app Y (x.act σ y)
end fundamentalGroup

structure Conclusion (X : Over (Spec (.of K))) : Prop where
  basePoint : Nonempty (GeomPoint X)
  projection (ξ : GeomPoint X) : ∃ pr : EtaleFundamentalGroup ξ →ₜ* Gal K, Function.Surjective pr ∧ ∀ γ σ, pr γ = σ ↔ Above γ σ
  equivalence (ξ : GeomPoint X) : Equivalence (Section.IsGeometricallyConjugate (ξ := ξ))
  bijection (ξ : GeomPoint X) : ∃ e : RatPoint X ≃ Quot (Section.IsGeometricallyConjugate (ξ := ξ)), ∀ x s, e x = Quot.mk _ s ↔ s.IsSectionOfPoint x

def SectionConjecture : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Over (Spec (.of K))) [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom], 2 ≤ genus X → Conclusion X

example {X : Over (Spec (.of K))} (ξ : GeomPoint X) (γ δ : EtaleFundamentalGroup ξ) (Y : Cover X) (y : (fibre ξ).obj Y) :
    (γ * δ).hom.app Y y = γ.hom.app Y (δ.hom.app Y y) := rfl

end SectionsAndComplements
