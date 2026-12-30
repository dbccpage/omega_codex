import Gln.AbelianVarieties.ThetaFunctions.Assembly.Lemmas
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.AlgebraicMapDefs
import Gln.AbelianVarieties.ThetaFunctions.Exponential.DifferentialsBaseChange
import Gln.AbelianVarieties.ThetaFunctions.FieldEmbeddings.CountableSubfield
import Gln.AbelianVarieties.ThetaFunctions.FieldEmbeddings.ComplexEmbedding
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.ConjugateExponentialStatement
import Gln.AbelianVarieties.ThetaFunctions.Exponential.Conjugate
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.BaseChange
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.StructureMorphism

namespace ThetaGeometricPoints.GeometricBaseChange

open Five CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : Fld} {A : AbVar K} {B : AbVar F}

theorem ext_of_sections {W Y S : Scheme.{0}} (t : W ⟶ Spec (.of Qb)) [LocallyOfFiniteType t]
    [IsReduced W] (i : Y ⟶ S) [IsSeparated i] {f g : W ⟶ Y} (h : f ≫ i = g ≫ i)
    (H : ∀ s : Spec (.of Qb) ⟶ W, s ≫ t = 𝟙 _ → s ≫ f = s ≫ g) : f = g := by
  have : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace t
  refine ext_of_fromSpecResidueField_eq f g i (closedPoints W) ?_ (fun x hx => ?_) h
  · rw [dense_iff_closure_eq, closure_closedPoints]
  · rw [← cancel_epi (Spec.map (residueFieldIsoBase t x hx).hom), ← Category.assoc,
      ← Category.assoc]
    exact H (pointOfClosedPoint t x hx) (pointOfClosedPoint_comp t x hx)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

noncomputable def mkPt (m : Spec (.of Ω) ⟶ A.X.left) (h : m ≫ A.X.hom = specMap a) : AdditiveValuedPoints A a :=
  ofHom (Over.homMk m h)

theorem alg_ext {f g : bar A ⟶ B.X.left} (h : f ≫ B.X.hom = g ≫ B.X.hom)
    (H : ∀ P : Geo A, sec (RingHom.id Qb) (id_comp_algebraMap K) P ≫ f = sec (RingHom.id Qb) (id_comp_algebraMap K) P ≫ g) : f = g := by
  refine ext_of_sections (pullback.snd _ _) B.X.hom h fun s hs => ?_
  have e : s = sec (RingHom.id Qb) (id_comp_algebraMap K) (mkPt (s ≫ pullback.fst _ _)
      (by rw [Category.assoc, pullback.condition, reassoc_of% hs])) :=
    pullback.hom_ext (by rw [sec_fst]; rfl) (by rw [sec_snd, specMap_id, hs])
  rw [e]
  exact H _

variable {φ φ' : Geo A →+ Geo B}

noncomputable def mor (h : IsAlg φ) : bar A ⟶ B.X.left := h.choose

@[reassoc] theorem mor_hom (h : IsAlg φ) :
    mor h ≫ B.X.hom = pullback.snd _ _ ≫ specMap (algebraMap F Qb) := h.choose_spec.1

theorem sec_mor (h : IsAlg φ) (P : Geo A) : sec (RingHom.id Qb) (id_comp_algebraMap K) P ≫ mor h = (φ P).mor :=
  (h.choose_spec.2 P _ (sec_fst _ _ _) (by rw [sec_snd, specMap_id])).symm

noncomputable def extFun (h : IsAlg φ) (e : Qb →+* Ω) (ha : e.comp (algebraMap K Qb) = a)
    (hb : e.comp (algebraMap F Qb) = b) (P : AdditiveValuedPoints A a) : AdditiveValuedPoints B b :=
  mkPt (sec e ha P ≫ mor h) (by
    rw [Category.assoc, mor_hom, sec_snd_assoc, StructureMorphism.specMap_comp, hb])

theorem extFun_id (h : IsAlg φ) (P : Geo A) : extFun h (RingHom.id Qb) (id_comp_algebraMap K) (id_comp_algebraMap F) P = φ P :=
  AdditiveValuedPoints.ext (sec_mor h P)

section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of Qb))

noncomputable def val (h : IsAlg φ) (x : Over.mk (t ≫ specMap (algebraMap K Qb)) ⟶ A.X) :
    Over.mk (t ≫ specMap (algebraMap F Qb)) ⟶ B.X :=
  Over.homMk (pullback.lift x.left t (Over.w x) ≫ mor h) ((Category.assoc _ _ _).trans (by
    rw [mor_hom, pullback.lift_snd_assoc]; rfl))

theorem over_val (h : IsAlg φ) {e : Qb →+* Ω} (ha : e.comp (algebraMap K Qb) = a)
    (hb : e.comp (algebraMap F Qb) = b) (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = specMap e)
    (x : Over.mk (t ≫ specMap (algebraMap K Qb)) ⟶ A.X) :
    ovr t hb s hs ≫ val t h x =
      (extFun h e ha hb (ofHom (ovr t ha s hs ≫ x))).hom := by
  apply Over.OverMorphism.ext
  change s ≫ pullback.lift _ _ _ ≫ mor h = sec _ _ _ ≫ mor h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, sec_fst]; rfl
  · rw [Category.assoc, pullback.lift_snd, sec_snd, hs]

theorem val_mul [LocallyOfFiniteType t] [IsReduced T] (h : IsAlg φ)
    (x y : Over.mk (t ≫ specMap (algebraMap K Qb)) ⟶ A.X) :
    val t h (x * y) = val t h x * val t h y := by
  apply Over.OverMorphism.ext
  refine ext_of_sections t B.X.hom ((Over.w _).trans (Over.w _).symm) fun s hs => ?_
  have hs' : s ≫ t = specMap (RingHom.id Qb) := by rw [hs, specMap_id]
  have k : ovr t (id_comp_algebraMap F) s hs' ≫ val t h (x * y) =
      ovr t (id_comp_algebraMap F) s hs' ≫ (val t h x * val t h y) := by
    rw [MonObj.comp_mul, over_val t h (id_comp_algebraMap K), over_val t h (id_comp_algebraMap K),
      over_val t h (id_comp_algebraMap K), extFun_id, extFun_id, extFun_id, MonObj.comp_mul]
    exact congrArg AdditiveValuedPoints.hom (φ.map_add _ _)
  exact congrArg CommaMorphism.left k

end Add

theorem extFun_add (h : IsAlg φ) (e : Qb →+* Ω) (ha : e.comp (algebraMap K Qb) = a)
    (hb : e.comp (algebraMap F Qb) = b) (P Q : AdditiveValuedPoints A a) :
    extFun h e ha hb (P + Q) = extFun h e ha hb P + extFun h e ha hb Q := by
  let u : bar A ⟶ Spec (.of Qb) := pullback.snd _ _
  let t : pullback u u ⟶ Spec (.of Qb) := pullback.fst u u ≫ u
  have : IsLocallyNoetherian (bar A) := LocallyOfFiniteType.isLocallyNoetherian u
  have : IsIntegral (pullback u u) := inferInstance
  let x : Over.mk (t ≫ specMap (algebraMap K Qb)) ⟶ A.X :=
    Over.homMk (pullback.fst u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition]; exact (Category.assoc _ _ _).symm))
  let y : Over.mk (t ≫ specMap (algebraMap K Qb)) ⟶ A.X :=
    Over.homMk (pullback.snd u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ _) pullback.condition.symm))
  let s : Spec (.of Ω) ⟶ pullback u u := pullback.lift (sec e ha P) (sec e ha Q)
    ((sec_snd _ _ _).trans (sec_snd _ _ _).symm)
  have hs : s ≫ t = specMap e := (pullback.lift_fst_assoc _ _ _ _).trans (sec_snd _ _ _)
  have hx : ovr t ha s hs ≫ x = P.hom :=
    Over.OverMorphism.ext ((pullback.lift_fst_assoc _ _ _ _).trans (sec_fst _ _ _))
  have hy : ovr t ha s hs ≫ y = Q.hom :=
    Over.OverMorphism.ext ((pullback.lift_snd_assoc _ _ _ _).trans (sec_fst _ _ _))
  have k := congrArg (ovr t hb s hs ≫ ·) (val_mul t h x y)
  simp only [MonObj.comp_mul, over_val t h ha] at k
  rw [hx, hy] at k
  exact k

noncomputable def ext (h : IsAlg φ) (e : Qb →+* Ω) (ha : e.comp (algebraMap K Qb) = a)
    (hb : e.comp (algebraMap F Qb) = b) : AdditiveValuedPoints A a →+ AdditiveValuedPoints B b :=
  AddMonoidHom.mk' (extFun h e ha hb) (extFun_add h e ha hb)

theorem map_ext (h : IsAlg φ) {e : Qb →+* Ω} (ha : e.comp (algebraMap K Qb) = a)
    (hb : e.comp (algebraMap F Qb) = b) {a' : K →+* Ω'} {b' : F →+* Ω'} (ψ : Ω →+* Ω')
    (ha' : ψ.comp a = a') (hb' : ψ.comp b = b') {e' : Qb →+* Ω'} (he : ψ.comp e = e')
    (ha'' : e'.comp (algebraMap K Qb) = a') (hb'' : e'.comp (algebraMap F Qb) = b') (P : AdditiveValuedPoints A a) :
    AdditiveValuedPoints.map B ψ hb' (ext h e ha hb P) = ext h e' ha'' hb'' (AdditiveValuedPoints.map A ψ ha' P) := by
  apply AdditiveValuedPoints.ext
  change specMap ψ ≫ sec _ _ _ ≫ mor h = sec _ _ _ ≫ mor h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, sec_fst, sec_fst]; rfl
  · rw [Category.assoc, sec_snd, sec_snd, StructureMorphism.specMap_comp, he]

theorem ext_map (h : IsAlg φ) {e : Qb →+* Ω} (ha : e.comp (algebraMap K Qb) = a)
    (hb : e.comp (algebraMap F Qb) = b) (P : Geo A) :
    ext h e ha hb (AdditiveValuedPoints.map A e ha P) = AdditiveValuedPoints.map B e hb (φ P) := by
  rw [← extFun_id h P]
  exact (map_ext h (id_comp_algebraMap K) (id_comp_algebraMap F) e ha hb rfl ha hb P).symm

noncomputable def tw (A : AbVar K) (g : Gal K) : bar A ⟶ bar A :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ specMap (g.1 : Qb →+* Qb)) (by
    rw [Category.assoc, StructureMorphism.specMap_comp, fix_comp, pullback.condition])

theorem sec_tw (g : Gal K) {e e' : Qb →+* Ω} (he : e.comp (g.1 : Qb →+* Qb) = e')
    (ha : e.comp (algebraMap K Qb) = a) (ha' : e'.comp (algebraMap K Qb) = a) (P : AdditiveValuedPoints A a) :
    sec e ha P ≫ tw A g = sec e' ha' P := by
  refine pullback.hom_ext ?_ ?_
  · rw [tw, Category.assoc, pullback.lift_fst, sec_fst, sec_fst]
  · rw [tw, Category.assoc, pullback.lift_snd, sec_snd_assoc, sec_snd, StructureMorphism.specMap_comp, he]

theorem sec_tw_mor (h : IsAlg φ) {g : Gal K} {g' : Gal F} (hg : g.1 = g'.1) (P : Geo A) :
    sec (RingHom.id Qb) (id_comp_algebraMap K) (g • P) ≫ tw A g ≫ mor h = (g' • φ P).mor := by
  rw [← Category.assoc, sec_tw g (e' := g.1) rfl (id_comp_algebraMap K) (fix_comp g)]
  exact congrArg AdditiveValuedPoints.mor ((ext_map h (fix_comp g) (hg ▸ fix_comp g') P).trans (by
    apply AdditiveValuedPoints.ext
    change specMap _ ≫ _ = specMap _ ≫ _
    rw [hg]))

theorem tw_mor_hom (h : IsAlg φ) {g : Gal K} {g' : Gal F} (hg : g.1 = g'.1) :
    (tw A g ≫ mor h) ≫ B.X.hom = pullback.snd _ _ ≫ specMap (algebraMap F Qb) := by
  rw [Category.assoc, mor_hom, tw, pullback.lift_snd_assoc, Category.assoc, StructureMorphism.specMap_comp, hg,
    fix_comp]

end ThetaGeometricPoints.GeometricBaseChange
