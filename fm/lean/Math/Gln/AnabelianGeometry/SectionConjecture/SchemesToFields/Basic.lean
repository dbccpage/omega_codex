import Gln.AnabelianGeometry.SectionConjecture.Statement.Schemes
import Gln.AnabelianGeometry.SectionConjecture.Statement.FunctionFields

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.SchemesToFields
open CategoryTheory AlgebraicGeometry Opposite SectionsAndComplements.FunctionField₂

variable {K : Type} [Field K] {X : Over (Spec (.of K))}

abbrev sp {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom f)

theorem sp_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T) :
    sp g ≫ sp f = sp (g.comp f) := by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem specMap_comp_assoc₂ {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T) {Z : Scheme}
    (h : Spec (.of R) ⟶ Z) : sp g ≫ sp f ≫ h = sp (g.comp f) ≫ h := by rw [← Category.assoc, sp_comp]

theorem specMap_id₈ (R : Type) [CommRing R] : sp (RingHom.id R) = 𝟙 _ := Spec.map_id _

theorem specMap_injective₁₂ {R S : Type} [CommRing R] [CommRing S] {f g : R →+* S} (h : sp f = sp g) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem exists_specMap_eq₃ {R S : Type} [CommRing R] [CommRing S] (f : Spec (.of S) ⟶ Spec (.of R)) : ∃ g : R →+* S, sp g = f :=
  ⟨(Spec.preimage f).hom, Spec.map_preimage f⟩

instance instIsFiniteHomSchemeObjOverLeftAndEtale (Y : Cover X) : IsFinite Y.obj.hom := Y.property.1
instance instEtaleHomSchemeObjOverLeftAndIsFinite (Y : Cover X) : Etale Y.obj.hom := Y.property.2

section fib
variable {T T' T'' : Scheme.{0}}

def fib (f : T ⟶ X.left) : Cover X ⥤ Type := ObjectProperty.ι _ ⋙ coyoneda.obj (op (Over.mk f))

def gp (ξ : GeomPoint X) : Spec (.of (AlgebraicClosure K)) ⟶ X.left := ξ.left

theorem geomPoint_comp_hom (ξ : GeomPoint X) : gp ξ ≫ X.hom = sp (algebraMap K (AlgebraicClosure K)) := Over.w ξ

theorem fibre_eq (ξ : GeomPoint X) : fibre ξ = fib (gp ξ) := rfl

def rp (x : RatPoint X) : Spec (.of K) ⟶ X.left := x.left

theorem ratPoint_comp_hom (x : RatPoint X) : rp x ≫ X.hom = 𝟙 _ := Over.w x

theorem geometricPoint_eq_specMap_comp_ratPoint (x : RatPoint X) : gp x.geometricPoint₂ = sp (algebraMap K (AlgebraicClosure K)) ≫ rp x := rfl

variable {f : T ⟶ X.left} {f' : T' ⟶ X.left} {f'' : T'' ⟶ X.left}

def lft {Y : Cover X} (y : (fib f).obj Y) : T ⟶ Y.obj.left := CommaMorphism.left y

theorem pt_eq {ξ : GeomPoint X} {Y : Cover X} (y : (fibre ξ).obj Y) : pt y = lft (f := gp ξ) y := rfl

theorem lift_comp_coverHom {Y : Cover X} (y : (fib f).obj Y) : lft y ≫ Y.obj.hom = f := Over.w (show Over.mk f ⟶ Y.obj from y)

theorem fibre_point_ext {Y : Cover X} {y y' : (fib f).obj Y} (h : lft y = lft y') : y = y' :=
  Over.OverMorphism.ext (f := show Over.mk f ⟶ Y.obj from y) (g := y') h

theorem pt_ext {ξ : GeomPoint X} {Y : Cover X} {y y' : (fibre ξ).obj Y} (h : pt y = pt y') : y = y' := fibre_point_ext (f := gp ξ) h

def mkFib {Y : Cover X} (z : T ⟶ Y.obj.left) (h : z ≫ Y.obj.hom = f) : (fib f).obj Y :=
  show Over.mk f ⟶ Y.obj from Over.homMk z h

@[simp] theorem lift_mkFib {Y : Cover X} (z : T ⟶ Y.obj.left) (h : z ≫ Y.obj.hom = f) : lft (mkFib z h) = z := rfl

theorem fibre_point_map {Y Y' : Cover X} (u : Y ⟶ Y') (y : (fib f).obj Y) : lft ((fib f).map u y) = lft y ≫ u.hom.left := rfl

def fibMap (g : T' ⟶ T) (h : g ≫ f = f') : fib f ⟶ fib f' :=
  Functor.whiskerLeft _ (coyoneda.map (Over.homMk (U := Over.mk f') (V := Over.mk f) g h).op)

@[simp] theorem lift_fibMap (g : T' ⟶ T) (h : g ≫ f = f') {Y : Cover X} (y : (fib f).obj Y) :
    lft ((fibMap g h).app Y y) = g ≫ lft y := rfl

theorem pt_act (x : RatPoint X) (σ : Gal K) {Y : Cover X} (y : (fibre x.geometricPoint₂).obj Y) : pt (x.act σ y) = spec σ ≫ pt y := rfl

theorem isIso_of_bijective {Φ Ψ : Cover X ⥤ Type} (p : Φ ⟶ Ψ) (h : ∀ Y, Function.Bijective (p.app Y)) : IsIso p :=
  haveI : ∀ Y, IsIso (p.app Y) := fun Y => (isIso_iff_bijective _).2 (h Y)
  NatIso.isIso_of_isIso_app p

theorem specMap_galois_comp {F E : Type} [Field F] [Field E] [Algebra F E] (g : E ≃ₐ[F] E) {Z : Scheme} (η : Spec (.of F) ⟶ Z) :
    sp (g : E →+* E) ≫ sp (algebraMap F E) ≫ η = sp (algebraMap F E) ≫ η := by
  rw [specMap_comp_assoc₂]
  congr 2
  exact RingHom.ext g.commutes

def galAut {F : Type} (E : Type) [Field F] [Field E] [Algebra F E] (η : Spec (.of F) ⟶ X.left) :
    (E ≃ₐ[F] E) →* Aut (fib (sp (algebraMap F E) ≫ η)) where
  toFun g :=
    { hom := fibMap (sp (g : E →+* E)) (specMap_galois_comp g η)
      inv := fibMap (sp (g.symm : E →+* E)) (specMap_galois_comp g.symm η)
      hom_inv_id := by
        ext Y y
        refine fibre_point_ext ?_
        change sp _ ≫ sp _ ≫ lft y = lft y
        rw [specMap_comp_assoc₂, show (g.symm : E →+* E).comp (g : E →+* E) = RingHom.id E from RingHom.ext g.symm_apply_apply, specMap_id₈,
          Category.id_comp]
      inv_hom_id := by
        ext Y y
        refine fibre_point_ext ?_
        change sp _ ≫ sp _ ≫ lft y = lft y
        rw [specMap_comp_assoc₂, show (g : E →+* E).comp (g.symm : E →+* E) = RingHom.id E from RingHom.ext g.apply_symm_apply, specMap_id₈,
          Category.id_comp] }
  map_one' := by
    refine Iso.ext ?_
    ext Y y
    refine fibre_point_ext ?_
    change sp (RingHom.id E) ≫ lft y = lft y
    rw [specMap_id₈, Category.id_comp]
  map_mul' g g' := by
    refine Iso.ext ?_
    ext Y y
    refine fibre_point_ext ?_
    change sp ((g : E →+* E).comp (g' : E →+* E)) ≫ lft y = sp _ ≫ sp _ ≫ lft y
    rw [specMap_comp_assoc₂]

@[simp] theorem lift_galAut {F E : Type} [Field F] [Field E] [Algebra F E] (η : Spec (.of F) ⟶ X.left) (g : E ≃ₐ[F] E)
    {Y : Cover X} (y : (fib (sp (algebraMap F E) ≫ η)).obj Y) :
    lft ((galAut E η g).hom.app Y y) = sp (g : E →+* E) ≫ lft y := rfl
end fib

section ev
variable {R S : Type} [CommRing R] [CommRing S] {Z : Scheme.{0}}

def ev (f : Spec (.of R) ⟶ Z) (U : Z.Opens) (h : ⊤ ≤ f ⁻¹ᵁ U) : Γ(Z, U) →+* R :=
  (f.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

theorem specMap_ev_comp_fromSpec (f : Spec (.of R) ⟶ Z) {U : Z.Opens} (hU : IsAffineOpen U) (h : ⊤ ≤ f ⁻¹ᵁ U) :
    sp (ev f U h) ≫ hU.fromSpec = f := by
  have := IsAffineOpen.SpecMap_appLE_fromSpec f hU (isAffineOpen_top _) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at this
  change Spec.map (f.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, this, ← Spec.map_comp_assoc, Iso.inv_hom_id, Spec.map_id, Category.id_comp]

theorem ev_unique {f : Spec (.of R) ⟶ Z} {U : Z.Opens} (hU : IsAffineOpen U) (h : ⊤ ≤ f ⁻¹ᵁ U) {φ : Γ(Z, U) →+* R}
    (e : sp φ ≫ hU.fromSpec = f) : ev f U h = φ :=
  specMap_injective₁₂ ((cancel_mono hU.fromSpec).1 ((specMap_ev_comp_fromSpec f hU h).trans e.symm))

theorem top_le_comp {Z' Z'' : Scheme.{0}} (g : Z'' ⟶ Z') {f : Z' ⟶ Z} {U : Z.Opens} (h : ⊤ ≤ f ⁻¹ᵁ U) :
    ⊤ ≤ (g ≫ f) ⁻¹ᵁ U := fun x _ => by simpa using h (Set.mem_univ (g x))

theorem ev_comp (φ : R →+* S) {f : Spec (.of R) ⟶ Z} {f' : Spec (.of S) ⟶ Z} (e : sp φ ≫ f = f') {U : Z.Opens}
    (hU : IsAffineOpen U) (h : ⊤ ≤ f ⁻¹ᵁ U) (h' : ⊤ ≤ f' ⁻¹ᵁ U) : ev f' U h' = φ.comp (ev f U h) :=
  ev_unique hU h' (by rw [← specMap_comp_assoc₂, specMap_ev_comp_fromSpec, e])

theorem top_le_of_closedPoint [IsLocalRing R] (f : Spec (.of R) ⟶ Z) {U : Z.Opens}
    (h : f (IsLocalRing.closedPoint R) ∈ U) : ⊤ ≤ f ⁻¹ᵁ U :=
  ((IsLocalRing.closedPoint_mem_iff (R := R) (f ⁻¹ᵁ U)).1 h).ge

theorem exists_affine [IsLocalRing R] (f : Spec (.of R) ⟶ Z) :
    ∃ U : Z.Opens, IsAffineOpen U ∧ (U : Set Z).Nonempty ∧ ⊤ ≤ f ⁻¹ᵁ U := by
  obtain ⟨_, ⟨U, hU, rfl⟩, h, -⟩ := Z.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f (IsLocalRing.closedPoint R))) isOpen_univ
  exact ⟨U, hU, ⟨_, h⟩, top_le_of_closedPoint f h⟩

theorem fromSpec_over {U : X.left.Opens} (hU : IsAffineOpen U) : hU.fromSpec ≫ X.hom = sp (algebraMap K (Fn X U)) := by
  have := IsAffineOpen.SpecMap_appLE_fromSpec X.hom (isAffineOpen_top _) hU le_top
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at this
  exact this.symm

def evK [Algebra K R] {f : Spec (.of R) ⟶ X.left} (hf : f ≫ X.hom = sp (algebraMap K R)) {U : X.left.Opens}
    (hU : IsAffineOpen U) (h : ⊤ ≤ f ⁻¹ᵁ U) : Fn X U →ₐ[K] R :=
  { show Fn X U →+* R from ev f U h with
    commutes' := fun a => by
      have : sp (show Fn X U →+* R from ev f U h) ≫ sp (algebraMap K (Fn X U)) = sp (algebraMap K R) := by
        rw [← hf, ← fromSpec_over hU]
        exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ X.hom) (specMap_ev_comp_fromSpec f hU h))
      rw [sp_comp] at this
      exact congr($(specMap_injective₁₂ this) a) }
end ev

variable (X) in
structure Generic (F : Type) [Field F] [Algebra K F] where
  η : Spec (.of F) ⟶ X.left
  overK : η ≫ X.hom = sp (algebraMap K F)
  top_le {U : X.left.Opens} (h : (U : Set X.left).Nonempty) : ⊤ ≤ η ⁻¹ᵁ U
  dedekind {U : X.left.Opens} (hU : IsAffineOpen U) (h : (U : Set X.left).Nonempty) : IsDedekindDomain (Fn X U)
  frac {U : X.left.Opens} (hU : IsAffineOpen U) (h : (U : Set X.left).Nonempty) :
    letI := (evK overK hU (top_le h)).toAlgebra
    IsFractionRing (Fn X U) F

def Generic.Cusps {F : Type} [Field F] [Algebra K F] (G : Generic X F) (S : Set (ValuationSubring F)) : Prop :=
  ∀ v : ValuationSubring F, IsPlace K v → (v ∉ S ↔ ∃ c : Spec (.of v) ⟶ X.left, sp v.subtype ≫ c = G.η)

abbrev Generic.ext {F : Type} [Field F] [Algebra K F] (G : Generic X F) (E : Type) [Field E] [Algebra F E] :
    Spec (.of E) ⟶ X.left := sp (algebraMap F E) ≫ G.η

theorem Generic.ext_over {F : Type} [Field F] [Algebra K F] (G : Generic X F) (E : Type) [Field E] [Algebra F E] [Algebra K E]
    [IsScalarTower K F E] : G.ext E ≫ X.hom = sp (algebraMap K E) := by
  rw [Category.assoc, G.overK, sp_comp, ← IsScalarTower.algebraMap_eq]

end SectionsAndComplements.SchemesToFields
