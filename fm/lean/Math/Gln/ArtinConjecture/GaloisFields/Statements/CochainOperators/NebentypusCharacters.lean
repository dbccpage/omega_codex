import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.ClosedForms
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
def NormDetIsHomomorphism : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)), OpenId 𝔞 → ∃ c0, ∀ cc ≥ c0,
  Ideal.Quotient.mk 𝔞 (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) ((ArtinSoluble.Iwasawa.of (A := c.O)) (normDetCharacter D 1))) = 1 ∧
  ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc,
    Ideal.Quotient.mk 𝔞 (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) ((ArtinSoluble.Iwasawa.of (A := c.O)) (normDetCharacter D (u * v)))) =
      Ideal.Quotient.mk 𝔞 (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) ((ArtinSoluble.Iwasawa.of (A := c.O)) (normDetCharacter D u))) *
      Ideal.Quotient.mk 𝔞 (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) ((ArtinSoluble.Iwasawa.of (A := c.O)) (normDetCharacter D v)))
def LogDetIsHomomorphism : Prop := ∀ (B : Base) (D : Datum B) (n cc : ℕ), 1 ≤ cc →
  logLowerBlockDet D n 1 = 1 ∧ ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc, logLowerBlockDet D n (u * v) = logLowerBlockDet D n u * logLowerBlockDet D n v
def InverseNebentypusIsHomomorphism : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)), OpenId 𝔞 → ∃ c0, ∀ cc ≥ c0,
  inverseNebentypus D c n 𝔞 1 = 1 ∧ ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc, inverseNebentypus D c n 𝔞 (u * v) = inverseNebentypus D c n 𝔞 u * inverseNebentypus D c n 𝔞 v
def NebentypusHomOfNormDetLogDet : Prop := NormDetIsHomomorphism → LogDetIsHomomorphism → InverseNebentypusIsHomomorphism
def LevelActionOfNebentypusHom : Prop := InverseNebentypusIsHomomorphism → DescendedLatticeIntegralStableAllBases → LevelSubgroupOpenCompactAllBases → LevelActionOnCoefficientsExistsAllBases
end ArtinGalois.Fam
