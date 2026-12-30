import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.CoordinateChange

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def ratFuncCoeffAutomorphism (τ : padicAbsGaloisGroup p) : RatFunc (Qb p) ≃+* RatFunc (Qb p) :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv (τ : Qb p ≃+* Qb p))

theorem ratFuncCoeffAutomorphism_X (τ : padicAbsGaloisGroup p) : ratFuncCoeffAutomorphism τ RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ratFuncCoeffAutomorphism, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  simp

theorem ratFuncCoeffAutomorphism_C (τ : padicAbsGaloisGroup p) (s : Qb p) :
    ratFuncCoeffAutomorphism τ (algebraMap (Qb p) (RatFunc (Qb p)) s) = algebraMap (Qb p) (RatFunc (Qb p)) (τ s) := by
  rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ratFuncCoeffAutomorphism, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  simp

variable {X : Ctx p} {A : Arith X}

def TwistedConstantsField (T : Pre0 A) (_τ : padicAbsGaloisGroup p) : Type := T.KK

variable (T : Pre0 A) (τ : padicAbsGaloisGroup p)

instance : Field (TwistedConstantsField T τ) := T.iF
instance twistedField_algebra_ratFunc : Algebra (RatFunc (Qb p)) (TwistedConstantsField T τ) :=
  ((algebraMap (RatFunc (Qb p)) T.KK).comp (ratFuncCoeffAutomorphism τ).toRingHom).toAlgebra
instance omAlgQ : Algebra (Qb p) (TwistedConstantsField T τ) :=
  ((algebraMap (Qb p) T.KK).comp (τ : Qb p →+* Qb p)).toAlgebra

theorem twistedConstantsField_algebraMap (s : Qb p) : algebraMap (Qb p) (TwistedConstantsField T τ) s = (algebraMap (Qb p) T.KK (τ s) : T.KK) := rfl
theorem twistedConstantsField_algebraMap_ratFunc (r : RatFunc (Qb p)) :
    algebraMap (RatFunc (Qb p)) (TwistedConstantsField T τ) r = (algebraMap (RatFunc (Qb p)) T.KK (ratFuncCoeffAutomorphism τ r) : T.KK) := rfl

instance twistedField_isScalarTower : IsScalarTower (Qb p) (RatFunc (Qb p)) (TwistedConstantsField T τ) :=
  IsScalarTower.of_algebraMap_eq fun s => by
    rw [twistedConstantsField_algebraMap, twistedConstantsField_algebraMap_ratFunc, ratFuncCoeffAutomorphism_C, ← IsScalarTower.algebraMap_apply]

end
end AbsoluteGrothendieck.CrossedProductTowers.OM
