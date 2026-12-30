import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.ExtremalEpi
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.AbelianVariety.PointHom

section
open Abc.Galois
namespace Abc.AbelianVariety

open CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : AlgNumberField} {A : Variety K} {B : Variety F}

noncomputable abbrev geometricFibre (A : Variety K) : Scheme.{0} :=
  pullback A.X.hom (specMorphism (algebraMap K AlgNumbers))

instance : IsIntegral (geometricFibre A) :=
  GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

def pointOfHom (x : specOverBase a ⟶ A.X) : ValuedPoint A a := Additive.ofMul x

theorem id_comp_algebraMap_algNumbers (K : AlgNumberField) :
    (RingHom.id AlgNumbers).comp (algebraMap K AlgNumbers) = algebraMap K AlgNumbers := rfl

noncomputable def liftPoint (e : AlgNumbers →+* Ω) (ha : e.comp (algebraMap K AlgNumbers) = a)
    (P : ValuedPoint A a) :
    Spec (.of Ω) ⟶ geometricFibre A :=
  pullback.lift P.toSchemeHom (specMorphism e) (by
    rw [toSchemeHom_comp_structure, specMap_comp_specMap, ha])

@[reassoc] theorem liftPoint_fst (e : AlgNumbers →+* Ω) (ha : e.comp (algebraMap K AlgNumbers) = a)
    (P : ValuedPoint A a) :
    liftPoint e ha P ≫ pullback.fst _ _ = P.toSchemeHom := pullback.lift_fst _ _ _

@[reassoc] theorem liftPoint_snd (e : AlgNumbers →+* Ω) (ha : e.comp (algebraMap K AlgNumbers) = a)
    (P : ValuedPoint A a) :
    liftPoint e ha P ≫ pullback.snd _ _ = specMorphism e := pullback.lift_snd _ _ _

theorem specMap_ringHom_id (R : Type) [CommRing R] : specMorphism (RingHom.id R) = 𝟙 _ := by
  simp [specMorphism]

variable {φ φ' : GeometricPoint A →+ GeometricPoint B}
section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of AlgNumbers))

noncomputable def homOverBase {e : AlgNumbers →+* Ω} (ha : e.comp (algebraMap K AlgNumbers) = a)
    (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = specMorphism e) :
    specOverBase a ⟶ Over.mk (t ≫ specMorphism (algebraMap K AlgNumbers)) :=
  Over.homMk s (by
    change s ≫ t ≫ _ = specMorphism a
    rw [reassoc_of% hs, specMap_comp_specMap, ha])

end Add

end Abc.AbelianVariety

end

section
open Abc.Galois
namespace Abc.AbelianVariety

open CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : AlgNumberField} {A : Variety K} {B : Variety F}

theorem hom_ext_of_sections {W Y S : Scheme.{0}} (t : W ⟶ Spec (.of AlgNumbers))
    [LocallyOfFiniteType t]
    [IsReduced W] (i : Y ⟶ S) [IsSeparated i] {f g : W ⟶ Y} (h : f ≫ i = g ≫ i)
    (H : ∀ s : Spec (.of AlgNumbers) ⟶ W, s ≫ t = 𝟙 _ → s ≫ f = s ≫ g) : f = g := by
  have : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace t
  refine ext_of_fromSpecResidueField_eq f g i (closedPoints W) ?_ (fun x hx => ?_) h
  · rw [dense_iff_closure_eq, closure_closedPoints]
  · rw [← cancel_epi (Spec.map (residueFieldIsoBase t x hx).hom), ← Category.assoc,
      ← Category.assoc]
    exact H (pointOfClosedPoint t x hx) (pointOfClosedPoint_comp t x hx)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

noncomputable def pointOfSchemeHom (m : Spec (.of Ω) ⟶ A.X.left)
    (h : m ≫ A.X.hom = specMorphism a) : ValuedPoint A a :=
  pointOfHom (Over.homMk m h)

theorem geometricFibre_hom_ext {f g : geometricFibre A ⟶ B.X.left} (h : f ≫ B.X.hom = g ≫ B.X.hom)
    (H : ∀ P : GeometricPoint A,
      liftPoint (RingHom.id AlgNumbers) (id_comp_algebraMap_algNumbers K) P ≫ f = liftPoint
      (RingHom.id AlgNumbers) (id_comp_algebraMap_algNumbers K) P ≫ g) : f = g := by
  refine hom_ext_of_sections (pullback.snd _ _) B.X.hom h fun s hs => ?_
  have e : s = liftPoint (RingHom.id AlgNumbers) (id_comp_algebraMap_algNumbers K)
    (pointOfSchemeHom (s ≫ pullback.fst _ _)
      (by rw [Category.assoc, pullback.condition, reassoc_of% hs])) :=
    pullback.hom_ext (by rw [liftPoint_fst]; rfl) (by rw [liftPoint_snd, specMap_ringHom_id, hs])
  rw [e]
  exact H _

variable {φ φ' : GeometricPoint A →+ GeometricPoint B}

noncomputable def underlyingHom (h : IsGeometricHom φ) : geometricFibre A ⟶ B.X.left := h.choose

@[reassoc] theorem underlyingHom_comp_structure (h : IsGeometricHom φ) :
    underlyingHom h ≫ B.X.hom = pullback.snd _ _ ≫ specMorphism (algebraMap F AlgNumbers) :=
      h.choose_spec.1

theorem liftPoint_comp_underlyingHom (h : IsGeometricHom φ) (P : GeometricPoint A) :
    liftPoint (RingHom.id AlgNumbers) (id_comp_algebraMap_algNumbers K) P ≫ underlyingHom h =
    (φ P).toSchemeHom :=
  (h.choose_spec.2 P _ (liftPoint_fst _ _ _) (by rw [liftPoint_snd, specMap_ringHom_id])).symm

noncomputable def extendFun (h : IsGeometricHom φ) (e : AlgNumbers →+* Ω)
    (ha : e.comp (algebraMap K AlgNumbers) = a)
    (hb : e.comp (algebraMap F AlgNumbers) = b) (P : ValuedPoint A a) : ValuedPoint B b :=
  pointOfSchemeHom (liftPoint e ha P ≫ underlyingHom h) (by
    rw [Category.assoc, underlyingHom_comp_structure, liftPoint_snd_assoc, specMap_comp_specMap,
      hb])

theorem extendFun_id (h : IsGeometricHom φ) (P : GeometricPoint A) :
    extendFun h (RingHom.id AlgNumbers) (id_comp_algebraMap_algNumbers K)
    (id_comp_algebraMap_algNumbers F) P = φ P :=
  ValuedPoint.ext (liftPoint_comp_underlyingHom h P)

section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of AlgNumbers))

noncomputable def mapSchemePoint (h : IsGeometricHom φ)
    (x : Over.mk (t ≫ specMorphism (algebraMap K AlgNumbers)) ⟶ A.X) :
    Over.mk (t ≫ specMorphism (algebraMap F AlgNumbers)) ⟶ B.X :=
  Over.homMk (pullback.lift x.left t (Over.w x) ≫ underlyingHom h) ((Category.assoc _ _ _).trans (by
    rw [underlyingHom_comp_structure, pullback.lift_snd_assoc]; rfl))

theorem homOverBase_comp_mapSchemePoint (h : IsGeometricHom φ) {e : AlgNumbers →+* Ω}
    (ha : e.comp (algebraMap K AlgNumbers) = a)
    (hb : e.comp (algebraMap F AlgNumbers) = b) (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = specMorphism e)
    (x : Over.mk (t ≫ specMorphism (algebraMap K AlgNumbers)) ⟶ A.X) :
    homOverBase t hb s hs ≫ mapSchemePoint t h x =
      (extendFun h e ha hb (pointOfHom (homOverBase t ha s hs ≫ x))).toOverHom := by
  apply Over.OverMorphism.ext
  change s ≫ pullback.lift _ _ _ ≫ underlyingHom h = liftPoint _ _ _ ≫ underlyingHom h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, liftPoint_fst]; rfl
  · rw [Category.assoc, pullback.lift_snd, liftPoint_snd, hs]

theorem mapSchemePoint_mul [LocallyOfFiniteType t] [IsReduced T] (h : IsGeometricHom φ)
    (x y : Over.mk (t ≫ specMorphism (algebraMap K AlgNumbers)) ⟶ A.X) :
    mapSchemePoint t h (x * y) = mapSchemePoint t h x * mapSchemePoint t h y := by
  apply Over.OverMorphism.ext
  refine hom_ext_of_sections t B.X.hom ((Over.w _).trans (Over.w _).symm) fun s hs => ?_
  have hs' : s ≫ t = specMorphism (RingHom.id AlgNumbers) := by rw [hs, specMap_ringHom_id]
  have k : homOverBase t (id_comp_algebraMap_algNumbers F) s hs' ≫ mapSchemePoint t h (x * y) =
      homOverBase t (id_comp_algebraMap_algNumbers F) s hs' ≫
        (mapSchemePoint t h x * mapSchemePoint t h y) := by
    rw [MonObj.comp_mul, homOverBase_comp_mapSchemePoint t h (id_comp_algebraMap_algNumbers K),
      homOverBase_comp_mapSchemePoint t h (id_comp_algebraMap_algNumbers K),
      homOverBase_comp_mapSchemePoint t h (id_comp_algebraMap_algNumbers K), extendFun_id,
        extendFun_id, extendFun_id, MonObj.comp_mul]
    exact congrArg ValuedPoint.toOverHom (φ.map_add _ _)
  exact congrArg CommaMorphism.left k

end Add

theorem extendFun_add (h : IsGeometricHom φ) (e : AlgNumbers →+* Ω)
    (ha : e.comp (algebraMap K AlgNumbers) = a)
    (hb : e.comp (algebraMap F AlgNumbers) = b) (P Q : ValuedPoint A a) :
    extendFun h e ha hb (P + Q) = extendFun h e ha hb P + extendFun h e ha hb Q := by
  let u : geometricFibre A ⟶ Spec (.of AlgNumbers) := pullback.snd _ _
  let t : pullback u u ⟶ Spec (.of AlgNumbers) := pullback.fst u u ≫ u
  have : IsLocallyNoetherian (geometricFibre A) := LocallyOfFiniteType.isLocallyNoetherian u
  have : IsIntegral (pullback u u) := inferInstance
  let x : Over.mk (t ≫ specMorphism (algebraMap K AlgNumbers)) ⟶ A.X :=
    Over.homMk (pullback.fst u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition]; exact (Category.assoc _ _ _).symm))
  let y : Over.mk (t ≫ specMorphism (algebraMap K AlgNumbers)) ⟶ A.X :=
    Over.homMk (pullback.snd u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ _) pullback.condition.symm))
  let s : Spec (.of Ω) ⟶ pullback u u := pullback.lift (liftPoint e ha P) (liftPoint e ha Q)
    ((liftPoint_snd _ _ _).trans (liftPoint_snd _ _ _).symm)
  have hs : s ≫ t = specMorphism e := (pullback.lift_fst_assoc _ _ _ _).trans (liftPoint_snd _ _ _)
  have hx : homOverBase t ha s hs ≫ x = P.toOverHom :=
    Over.OverMorphism.ext ((pullback.lift_fst_assoc _ _ _ _).trans (liftPoint_fst _ _ _))
  have hy : homOverBase t ha s hs ≫ y = Q.toOverHom :=
    Over.OverMorphism.ext ((pullback.lift_snd_assoc _ _ _ _).trans (liftPoint_fst _ _ _))
  have k := congrArg (homOverBase t hb s hs ≫ ·) (mapSchemePoint_mul t h x y)
  simp only [MonObj.comp_mul, homOverBase_comp_mapSchemePoint t h ha] at k
  rw [hx, hy] at k
  exact k

noncomputable def extendHom (h : IsGeometricHom φ) (e : AlgNumbers →+* Ω)
    (ha : e.comp (algebraMap K AlgNumbers) = a)
    (hb : e.comp (algebraMap F AlgNumbers) = b) : ValuedPoint A a →+ ValuedPoint B b :=
  AddMonoidHom.mk' (extendFun h e ha hb) (extendFun_add h e ha hb)

theorem map_extendHom (h : IsGeometricHom φ) {e : AlgNumbers →+* Ω}
    (ha : e.comp (algebraMap K AlgNumbers) = a)
    (hb : e.comp (algebraMap F AlgNumbers) = b) {a' : K →+* Ω'} {b' : F →+* Ω'} (ψ : Ω →+* Ω')
    (ha' : ψ.comp a = a') (hb' : ψ.comp b = b') {e' : AlgNumbers →+* Ω'} (he : ψ.comp e = e')
    (ha'' : e'.comp (algebraMap K AlgNumbers) = a') (hb'' : e'.comp (algebraMap F AlgNumbers) = b')
      (P : ValuedPoint A a) :
    ValuedPoint.mapRing B ψ hb' (extendHom h e ha hb P) = extendHom h e' ha'' hb''
      (ValuedPoint.mapRing A ψ ha' P) := by
  apply ValuedPoint.ext
  change specMorphism ψ ≫ liftPoint _ _ _ ≫ underlyingHom h = liftPoint _ _ _ ≫ underlyingHom h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, liftPoint_fst, liftPoint_fst]; rfl
  · rw [Category.assoc, liftPoint_snd, liftPoint_snd, specMap_comp_specMap, he]

theorem extendHom_map (h : IsGeometricHom φ) {e : AlgNumbers →+* Ω}
    (ha : e.comp (algebraMap K AlgNumbers) = a)
    (hb : e.comp (algebraMap F AlgNumbers) = b) (P : GeometricPoint A) :
    extendHom h e ha hb (ValuedPoint.mapRing A e ha P) = ValuedPoint.mapRing B e hb (φ P) := by
  rw [← extendFun_id h P]
  exact (map_extendHom h (id_comp_algebraMap_algNumbers K) (id_comp_algebraMap_algNumbers F) e ha hb
    rfl ha hb P).symm

noncomputable def galoisTwist (A : Variety K) (g : AbsGalois K) :
    geometricFibre A ⟶ geometricFibre A :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ specMorphism
    (g.1 : AlgNumbers →+* AlgNumbers)) (by
    rw [Category.assoc, specMap_comp_specMap, galois_comp_algebraMap, pullback.condition])

theorem liftPoint_comp_galoisTwist (g : AbsGalois K) {e e' : AlgNumbers →+* Ω}
    (he : e.comp (g.1 : AlgNumbers →+* AlgNumbers) = e')
    (ha : e.comp (algebraMap K AlgNumbers) = a) (ha' : e'.comp (algebraMap K AlgNumbers) = a)
      (P : ValuedPoint A a) :
    liftPoint e ha P ≫ galoisTwist A g = liftPoint e' ha' P := by
  refine pullback.hom_ext ?_ ?_
  · rw [galoisTwist, Category.assoc, pullback.lift_fst, liftPoint_fst, liftPoint_fst]
  · rw [galoisTwist, Category.assoc, pullback.lift_snd, liftPoint_snd_assoc, liftPoint_snd,
      specMap_comp_specMap, he]

theorem liftPoint_smul_comp_galoisTwist (h : IsGeometricHom φ) {g : AbsGalois K} {g' : AbsGalois F}
    (hg : g.1 = g'.1) (P : GeometricPoint A) :
    liftPoint (RingHom.id AlgNumbers) (id_comp_algebraMap_algNumbers K)
      (g • P) ≫ galoisTwist A g ≫ underlyingHom h = (g' • φ P).toSchemeHom := by
  rw [← Category.assoc, liftPoint_comp_galoisTwist g (e' :=
    g.1) rfl (id_comp_algebraMap_algNumbers K) (galois_comp_algebraMap g)]
  exact congrArg ValuedPoint.toSchemeHom ((extendHom_map h (galois_comp_algebraMap g)
    (hg ▸ galois_comp_algebraMap g') P).trans (by
    apply ValuedPoint.ext
    change specMorphism _ ≫ _ = specMorphism _ ≫ _
    rw [hg]))

theorem galoisTwist_underlyingHom_comp_structure (h : IsGeometricHom φ) {g : AbsGalois K}
    {g' : AbsGalois F} (hg : g.1 = g'.1) :
    (galoisTwist A g ≫ underlyingHom h) ≫ B.X.hom = pullback.snd _ _ ≫ specMorphism
      (algebraMap F AlgNumbers) := by
  rw [Category.assoc, underlyingHom_comp_structure, galoisTwist, pullback.lift_snd_assoc,
    Category.assoc, specMap_comp_specMap, hg,
    galois_comp_algebraMap]

end Abc.AbelianVariety

end

section
open Abc.Galois
namespace Abc.AbelianVariety

open CategoryTheory AlgebraicGeometry Limits MonObj MonoidalCategory CartesianMonoidalCategory
section
variable {K : AlgNumberField}

theorem isReduced_tensor_algNumbers (L : Type) [Field L] [Algebra K L] :
    IsReduced (TensorProduct K L AlgNumbers) := by
  refine IsReduced.tensorProduct_of_flat_of_forall_fg fun B hB => ?_
  have := (Subalgebra.fg_iff_finiteType B).1 hB
  let _ : Field B := (Subalgebra.isField_of_algebraic B).toField
  have : Algebra.IsAlgebraic K B := .of_injective B.val Subtype.val_injective
  have : Algebra.FormallyUnramified K B := .of_isSeparable K B
  exact Algebra.FormallyUnramified.isReduced_of_field L _

instance : GeometricallyReduced (specMorphism (algebraMap K AlgNumbers)) := by
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.2 fun L _ _ => ?_⟩
  have := isReduced_tensor_algNumbers (K := K) L
  exact isReduced_of_isOpenImmersion (pullbackSymmetry _ _ ≪≫ pullbackSpecIso K L AlgNumbers).hom

instance : Flat (specMorphism (algebraMap K AlgNumbers)) := inferInstance

instance : Surjective (specMorphism (algebraMap K AlgNumbers)) := inferInstance

theorem exists_galois_comp_eq {Ω : Type} [Field Ω] {e e' : AlgNumbers →+* Ω}
    (h : e.comp (algebraMap K AlgNumbers) = e'.comp (algebraMap K AlgNumbers)) :
    ∃ g : AbsGalois K, e.comp (g.1 : AlgNumbers →+* AlgNumbers) = e' := by
  let _ : Algebra AlgNumbers Ω := e.toAlgebra
  let φ : AlgNumbers →ₐ[K] Ω := ⟨e', fun x => (RingHom.congr_fun h x).symm⟩
  exact ⟨⟨(φ.restrictNormal' AlgNumbers).toRingEquiv, fun z hz =>
    (φ.restrictNormal' AlgNumbers).commutes ⟨z, hz⟩⟩,
    RingHom.ext fun x => φ.restrictNormal_commutes AlgNumbers x⟩

variable {A B : Variety K} {φ : GeometricPoint A →+ GeometricPoint B}

theorem twist_comp_mor (h : IsRationalHom φ) (g : AbsGalois K) :
    galoisTwist A g ≫ underlyingHom h.alg = underlyingHom h.alg :=
  geometricFibre_hom_ext ((galoisTwist_underlyingHom_comp_structure h.alg rfl).trans
    (underlyingHom_comp_structure h.alg).symm) fun P => by
    rw [← smul_inv_smul g P, liftPoint_smul_comp_galoisTwist h.alg rfl,
      liftPoint_comp_underlyingHom, smul_inv_smul, ← h.smul,
      smul_inv_smul]

theorem comp_mor_eq_of_fst_eq (h : IsRationalHom φ) {Ω : Type} [Field Ω]
    {a b : Spec (.of Ω) ⟶ geometricFibre A}
    (e : a ≫ pullback.fst _ _ = b ≫ pullback.fst _ _) :
      a ≫ underlyingHom h.alg = b ≫ underlyingHom h.alg := by
  obtain ⟨⟨e₁⟩, h₁⟩ := Spec.map_surjective (a ≫ pullback.snd _ _)
  obtain ⟨⟨e₂⟩, h₂⟩ := Spec.map_surjective (b ≫ pullback.snd _ _)
  change specMorphism e₁ = _ at h₁
  change specMorphism e₂ = _ at h₂
  obtain ⟨g, rfl⟩ := exists_galois_comp_eq (K := K) (e := e₁) (e' := e₂) (by
    have : specMorphism (e₁.comp (algebraMap K AlgNumbers)) = specMorphism
      (e₂.comp (algebraMap K AlgNumbers)) := by
      rw [← specMap_comp_specMap, ← specMap_comp_specMap, h₁, h₂, Category.assoc, Category.assoc,
        ← pullback.condition, reassoc_of% e]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this))
  have : b = a ≫ galoisTwist A g := pullback.hom_ext
    (by rw [galoisTwist, Category.assoc, pullback.lift_fst, e])
    (by rw [galoisTwist, Category.assoc, pullback.lift_snd, ← h₂, ← Category.assoc, ← h₁,
      specMap_comp_specMap])
  rw [this, Category.assoc, twist_comp_mor h]

theorem hom_ext_geometricPoints {u v : A.X ⟶ B.X} (h : ∀ P : GeometricPoint A,
    P.toOverHom ≫ u = P.toOverHom ≫ v) : u = v := by
  apply Over.OverMorphism.ext
  rw [← cancel_epi (pullback.fst A.X.hom (specMorphism (algebraMap K AlgNumbers)))]
  refine geometricFibre_hom_ext (by rw [Category.assoc, Category.assoc, Over.w, Over.w]) fun P => ?_
  rw [liftPoint_fst_assoc, liftPoint_fst_assoc]
  exact congrArg CommaMorphism.left (h P)

theorem exists_hom_of_equivariant (h : IsRationalHom φ) :
    ∃ f : A.X ⟶ B.X, ∀ P, (φ P).toOverHom = P.toOverHom ≫ f := by
  let p := pullback.fst A.X.hom (specMorphism (algebraMap K AlgNumbers))
  have : IsLocallyNoetherian (geometricFibre A) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd A.X.hom
      (specMorphism (algebraMap K AlgNumbers)))
  have k : pullback.fst p p ≫ underlyingHom h.alg = pullback.snd p p ≫ underlyingHom h.alg :=
    ext_of_fromSpecResidueField_eq _ _ B.X.hom Set.univ dense_univ
      (fun x _ => by
        rw [← Category.assoc, ← Category.assoc]
        exact comp_mor_eq_of_fst_eq h (Ω := (pullback p p).residueField x) (by
          rw [Category.assoc, Category.assoc, pullback.condition]))
      (by rw [Category.assoc, Category.assoc, underlyingHom_comp_structure, ← pullback.condition,
        pullback.condition_assoc])
  let f := EffectiveEpi.desc p (underlyingHom h.alg) fun a b e => by
    rw [← pullback.lift_fst a b e, Category.assoc, k, pullback.lift_snd_assoc]
  have hf : p ≫ f = underlyingHom h.alg := EffectiveEpi.fac _ _ _
  refine ⟨Over.homMk f (by
    rw [← cancel_epi p, reassoc_of% hf, underlyingHom_comp_structure, pullback.condition]),
    fun P => Over.OverMorphism.ext ?_⟩
  change (φ P).toSchemeHom = P.toSchemeHom ≫ f
  rw [← liftPoint_comp_underlyingHom h.alg, ← hf, liftPoint_fst_assoc]

end

end Abc.AbelianVariety

end

section
open Abc.Galois
namespace Abc.AbelianVariety

open CategoryTheory AlgebraicGeometry Limits
open scoped TensorProduct
variable {K : AlgNumberField} {A B : Variety K}

theorem specMap_galois_comp_base (g : AbsGalois K) :
    specMorphism (g.1 : AlgNumbers →+* AlgNumbers) ≫ specMorphism
      (algebraMap K AlgNumbers) = specMorphism (algebraMap K AlgNumbers) := by
  rw [specMap_comp_specMap, galois_comp_algebraMap]

noncomputable def galoisLift (A : Variety K) (g : AbsGalois K) :
    pullback A.X.hom (specMorphism (algebraMap K AlgNumbers)) ⟶ pullback A.X.hom
      (specMorphism (algebraMap K AlgNumbers)) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ specMorphism
    (g.1 : AlgNumbers →+* AlgNumbers)) (by
    rw [Category.assoc, specMap_galois_comp_base, pullback.condition])

noncomputable def geometricSection (P : GeometricPoint A) :
    Spec (.of AlgNumbers) ⟶ pullback A.X.hom (specMorphism (algebraMap K AlgNumbers)) :=
  pullback.lift P.toSchemeHom (𝟙 _) ((toSchemeHom_comp_structure P).trans (Category.id_comp _).symm)

theorem geometricSection_smul_comp_galoisLift (g : AbsGalois K) (P : GeometricPoint A) :
    geometricSection (g • P) ≫ galoisLift A g = specMorphism (g.1 : AlgNumbers →+* AlgNumbers) ≫
      geometricSection P := by
  apply pullback.hom_ext
  · simp only [galoisLift, geometricSection, Category.assoc, pullback.lift_fst]
    rfl
  · simp only [galoisLift, geometricSection, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc,
      Category.id_comp, Category.comp_id]

theorem isAlgebraicMap_galois_conj {φ : GeometricPoint A →+ GeometricPoint B} (h : IsGeometricHom φ)
    (g : AbsGalois K) :
    IsGeometricHom ((DistribSMul.toAddMonoidHom (GeometricPoint B) g).comp
      (φ.comp (DistribSMul.toAddMonoidHom (GeometricPoint A) g⁻¹))) := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨galoisLift A g ≫ f, ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf, galoisLift, pullback.lift_snd_assoc, Category.assoc,
      specMap_galois_comp_base]
  · obtain rfl : s = geometricSection (g • g⁻¹ • P) := pullback.hom_ext
      (by rw [h₁, smul_inv_smul, geometricSection, pullback.lift_fst]) (by
        rw [h₂, geometricSection, pullback.lift_snd])
    rw [← Category.assoc, geometricSection_smul_comp_galoisLift, Category.assoc,
      ← h _ (geometricSection (g⁻¹ • P)) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)]
    rfl

end Abc.AbelianVariety

end
