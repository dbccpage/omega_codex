import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.FinitenessAndHeckeHomomorphism
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
section NormalizedSymmetricOperators
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} {cc : ℕ}
variable (ψP ψM : AuxiliaryLevelPlace D n → ℕ → LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) (i : ℕ)
def normalizedSymmetricHeckeCoeff (w : AuxiliaryLevelPlace D n) (l : ℕ) : Module.End (Rb D c n 𝔞) ((LevelQuotientCochains D c W0 n 𝔞 cc).homology i) :=
  Ring.inverse (hop (ψP w (B.b + 1)) i) * symmetricHeckeCoeff ψP ψM i w l
def NormalizedSymmetricOperatorAlgebra : Subalgebra (Rb D c n 𝔞) (Module.End (Rb D c n 𝔞) ((LevelQuotientCochains D c W0 n 𝔞 cc).homology i)) :=
  Algebra.adjoin _ (Set.range fun p : AuxiliaryLevelPlace D n × ℕ => normalizedSymmetricHeckeCoeff ψP ψM i p.1 p.2)
end NormalizedSymmetricOperators
def ResCorCommutesNormalized : Prop := ForAllLevelComparisonData fun {B} _ _ _ _ _ _ _ ψP ψM ψΥ i =>
  (∀ w, IsUnit (hop (ψP w (B.b + 1)) i)) ∧ ∀ t ∈ NormalizedSymmetricOperatorAlgebra ψP ψM i, Commute t (hop ψΥ i)
def LocBridge2 : Prop := ForAllLevelComparisonData fun _ _ _ _ _ _ ψU ψP ψM _ i =>
  ∀ t ∈ BlockSymmetricOperatorAlgebra ψP ψM i, ∃ t' ∈ NormalizedSymmetricOperatorAlgebra ψP ψM i, ∀ y ∈ P3b ψU ψP ψM i, t y = t' y
def ResCorNormalizedOfHeckeHom : Prop := OpsIn2 → ArtinGalois.ParahoricJacquetModule.ParahoricHeckeRestrictionBijective → HeckeHom → ResCorCommutesNormalized
def LocBridge2N : Prop := OpsIn2 → LevelCohomologyFiniteLength → HeckeHom → ResCorCommutesNormalized → LocBridge2
def ResCorIdentityOfNormalized : Prop := OpsIn2 → ArtinGalois.ParahoricJacquetModule.ParahoricHeckeRestrictionBijective → LevelCohomologyFiniteLength → ResCorCommutesNormalized → HeckeHom → LocBridge2 → IdPhi → IdempotentSandwichIdentity
end ArtinGalois.Fam
