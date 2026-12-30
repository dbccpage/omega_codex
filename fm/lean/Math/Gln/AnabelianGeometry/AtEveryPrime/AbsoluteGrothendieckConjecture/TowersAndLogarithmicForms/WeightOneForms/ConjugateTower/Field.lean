import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.Field
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.TowerDefs

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

def TwistedConstantsFieldAtEveryPrime (T : Pre0AtEveryPrime A) (_τ : padicAbsGaloisGroup p) : Type := T.KK
variable (T : Pre0AtEveryPrime A) (τ : padicAbsGaloisGroup p)

instance instFieldTwistedConstantsFieldAtEveryPrime : Field (TwistedConstantsFieldAtEveryPrime T τ) := T.iF

instance twistedField_algebra_ratFunc_atEveryPrime : Algebra (RatFunc (Qb p)) (TwistedConstantsFieldAtEveryPrime T τ) :=
  ((algebraMap (RatFunc (Qb p)) T.KK).comp (ratFuncCoeffAutomorphism τ).toRingHom).toAlgebra

instance omAlgQAtEveryPrime : Algebra (Qb p) (TwistedConstantsFieldAtEveryPrime T τ) :=
  ((algebraMap (Qb p) T.KK).comp (τ : Qb p →+* Qb p)).toAlgebra

theorem twistedConstantsField_algebraMap_atEveryPrime (s : Qb p) : algebraMap (Qb p) (TwistedConstantsFieldAtEveryPrime T τ) s = (algebraMap (Qb p) T.KK (τ s) : T.KK) := rfl

theorem twistedConstantsField_algebraMap_ratFunc_atEveryPrime (r : RatFunc (Qb p)) :
    algebraMap (RatFunc (Qb p)) (TwistedConstantsFieldAtEveryPrime T τ) r = (algebraMap (RatFunc (Qb p)) T.KK (ratFuncCoeffAutomorphism τ r) : T.KK) := rfl

instance twistedField_isScalarTower_atEveryPrime : IsScalarTower (Qb p) (RatFunc (Qb p)) (TwistedConstantsFieldAtEveryPrime T τ) :=
  IsScalarTower.of_algebraMap_eq fun s => by
    rw [twistedConstantsField_algebraMap_atEveryPrime, twistedConstantsField_algebraMap_ratFunc_atEveryPrime, ratFuncCoeffAutomorphism_C, ← IsScalarTower.algebraMap_apply]

end

end AbsoluteGrothendieck.CrossedProductTowers.OM
