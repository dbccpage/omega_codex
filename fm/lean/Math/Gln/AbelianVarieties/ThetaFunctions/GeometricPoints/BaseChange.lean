import Gln.AbelianVarieties.ThetaFunctions.Algebraization.UniformizationDefs
import Gln.AbelianVarieties.ThetaFunctions.Algebraization.LawPart02
import Gln.AbelianVarieties.ThetaFunctions.Algebraization.PolynomialLemmas
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.StructureMorphism

namespace ThetaGeometricPoints.GeometricBaseChange

open Five CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : Fld} {A : AbVar K} {B : AbVar F}

noncomputable abbrev bar (A : AbVar K) : Scheme.{0} :=
  pullback A.X.hom (specMap (algebraMap K Qb))

instance : IsIntegral (bar A) :=
  GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

def ofHom (x : spec a ⟶ A.X) : AdditiveValuedPoints A a := Additive.ofMul x

theorem id_comp_algebraMap (K : Fld) : (RingHom.id Qb).comp (algebraMap K Qb) = algebraMap K Qb := rfl

noncomputable def sec (e : Qb →+* Ω) (ha : e.comp (algebraMap K Qb) = a) (P : AdditiveValuedPoints A a) :
    Spec (.of Ω) ⟶ bar A :=
  pullback.lift P.mor (specMap e) (by rw [StructureMorphism.mor_comp, StructureMorphism.specMap_comp, ha])

@[reassoc] theorem sec_fst (e : Qb →+* Ω) (ha : e.comp (algebraMap K Qb) = a) (P : AdditiveValuedPoints A a) :
    sec e ha P ≫ pullback.fst _ _ = P.mor := pullback.lift_fst _ _ _

@[reassoc] theorem sec_snd (e : Qb →+* Ω) (ha : e.comp (algebraMap K Qb) = a) (P : AdditiveValuedPoints A a) :
    sec e ha P ≫ pullback.snd _ _ = specMap e := pullback.lift_snd _ _ _

theorem specMap_id (R : Type) [CommRing R] : specMap (RingHom.id R) = 𝟙 _ := by simp [specMap]

variable {φ φ' : Geo A →+ Geo B}
section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of Qb))

noncomputable def ovr {e : Qb →+* Ω} (ha : e.comp (algebraMap K Qb) = a)
    (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = specMap e) :
    spec a ⟶ Over.mk (t ≫ specMap (algebraMap K Qb)) :=
  Over.homMk s (by
    change s ≫ t ≫ _ = specMap a
    rw [reassoc_of% hs, StructureMorphism.specMap_comp, ha])

end Add

end ThetaGeometricPoints.GeometricBaseChange
