import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Statement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP
open CategoryTheory AlgebraicGeometry SectionsAndComplements AnabelianReciprocityLaw

variable {K : Type} [Field K] {C C' : Over (Spec (.of K))} {ξ : GeomPoint C} {ξ' : GeomPoint C'}

def coverPullback (u : C ≅ C') : SectionsAndComplements.Cover C' ⥤ SectionsAndComplements.Cover C :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Over.map u.inv.left) fun ⟨Y, _, _⟩ =>
    have : IsIso u.inv.left := ((Over.forget _).mapIso u).isIso_inv
    ⟨inferInstanceAs (IsFinite (Y.hom ≫ u.inv.left)), inferInstanceAs (Etale (Y.hom ≫ u.inv.left))⟩

theorem comp_inv_left_eq_iff (u : C ≅ C') {T Y : Scheme} (y : T ⟶ Y) (π : Y ⟶ C'.left) (x : T ⟶ C.left) :
    y ≫ π ≫ u.inv.left = x ↔ y ≫ π = x ≫ u.hom.left := by
  rw [← Category.assoc]
  exact ((Over.forget _).mapIso u).comp_inv_eq

def fibreCoverPullback (u : C ≅ C') (ξ : GeomPoint C) : coverPullback u ⋙ fibre ξ ≅ fibre (ξ ≫ u.hom) :=
  NatIso.ofComponents (fun Y => Equiv.toIso
    { toFun y := Over.homMk (pt y :) ((comp_inv_left_eq_iff u _ Y.obj.hom _).1 (Over.w y))
      invFun y := Over.homMk (pt y :) ((comp_inv_left_eq_iff u _ Y.obj.hom _).2 (Over.w y))
      left_inv _ := rfl
      right_inv _ := rfl }) fun _ => rfl

def inducedOnPi1 (u : C ≅ C') (q : fibre (ξ ≫ u.hom) ≅ fibre ξ') (γ : EtaleFundamentalGroup ξ) : EtaleFundamentalGroup ξ' :=
  q.conjAut ((fibreCoverPullback u ξ).conjAut (Functor.isoWhiskerLeft (coverPullback u) γ))

def IsProIdentification (p : ℕ) (X : Extension K) (f : EtaleFundamentalGroup ξ →ₜ* X.E) : Prop :=
  SmoothOfRelativeDimension 1 C.hom ∧ IsSeparated C.hom ∧ QuasiCompact C.hom ∧ GeometricallyConnected C.hom ∧
    ∃ D : Subgroup (EtaleFundamentalGroup ξ), (∀ (γ : EtaleFundamentalGroup ξ) σ, Above γ σ → X.proj (f γ) = σ) ∧
      (∀ γ, γ ∈ D ↔ Above γ 1) ∧ f '' D = X.Δ ∧
      (∀ γ : D, f γ = 1 ↔ ∀ N : OpenNormalSubgroup D, IsPGroup p (D ⧸ N.toSubgroup) → γ ∈ N) ∧
      SetLike.coe '' X.cuspGroups = Set.image f '' cuspidalInertia ξ

def RespectsIdentifications {X : Extension K} (f : EtaleFundamentalGroup ξ →ₜ* X.E) (f' : EtaleFundamentalGroup ξ' →ₜ* X.E) (u : C ≅ C') : Prop :=
  ∃ q : fibre (ξ ≫ u.hom) ≅ fibre ξ', Above q 1 ∧ ∀ γ, f' (inducedOnPi1 u q γ) = f γ

def CurveIsUniqueUpToUniqueIso : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (X : Extension K), IsProHyperbolic p X →
    ∀ (C C' : Over (Spec (.of K))) (ξ : GeomPoint C) (ξ' : GeomPoint C') (f : EtaleFundamentalGroup ξ →ₜ* X.E) (f' : EtaleFundamentalGroup ξ' →ₜ* X.E),
      IsProIdentification p X f → IsProIdentification p X f' → ∃! u : C ≅ C', RespectsIdentifications f f' u

end MainClauses.AnabelianReciprocity.ProP
