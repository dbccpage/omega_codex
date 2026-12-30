import Gln.AbelianVarieties.ThetaFunctions.Assembly.Lemmas
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.Defs
import Gln.AbelianVarieties.ThetaFunctions.Reduction.AbelianVarietyDefs

namespace ThetaGeometricPoints

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Five
section Points
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

end Points

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

end Points

variable {K F : Fld}

def IsAlg {A : AbVar K} {B : AbVar F} (φ : Geo A →+ Geo B) : Prop :=
  ∃ f : pullback A.X.hom (specMap (algebraMap K Qb)) ⟶ B.X.left,
    f ≫ B.X.hom = pullback.snd _ _ ≫ specMap (algebraMap F Qb) ∧
    ∀ (P : Geo A) (s : Spec (.of Qb) ⟶ pullback A.X.hom (specMap (algebraMap K Qb))),
      s ≫ pullback.fst _ _ = P.mor → s ≫ pullback.snd _ _ = 𝟙 _ → (φ P).mor = s ≫ f

structure IsHom {A B : AbVar K} (φ : Geo A →+ Geo B) : Prop where
  alg : IsAlg φ
  smul : ∀ (g : Gal K) P, φ (g • P) = g • φ P

attribute [instance] Emb.prime

variable [NumberField K]
end ThetaGeometricPoints
