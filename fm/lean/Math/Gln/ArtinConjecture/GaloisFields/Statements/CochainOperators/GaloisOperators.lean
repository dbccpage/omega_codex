import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.ClosedForms
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
open CategoryTheory
def AdExt {B : Base} (D : Datum B) (γ : AbsGaloisRat) (hγ : GalK D γ) (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K) : Prop :=
  (∀ x : D.K, a (algebraMap D.K _ x) = algebraMap D.K _ (gRes D γ hγ x)) ∧ Continuous a
def IsGalOpAP {B : Base} (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ) (γ : AbsGaloisRat) (hγ' : GalK D γ⁻¹)
    (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K) (P : AmbientWeightTensorSpace (WFb W0) →ₗ[Ql B.p] AmbientWeightTensorSpace (WFb W0))
    (hP : ∀ x ∈ DescendedBasicLattice c W0, P x ∈ DescendedBasicLattice c W0)
    (φ : Rep.res (gK D γ⁻¹ hγ') (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) : Prop :=
  ∀ f g, (φ.hom.toLinearMap f).1 (gA D a γ g) = LinearMap.baseChange (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ((P.restrictScalars c.O).restrict hP) (f.1 g)
def GalCore : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ) (γ : AbsGaloisRat)
  (hγ : GalK D γ) (hγ' : GalK D γ⁻¹) a (P : AmbientWeightTensorSpace (WFb W0) →ₗ[Ql B.p] AmbientWeightTensorSpace (WFb W0)) (hP : ∀ x ∈ DescendedBasicLattice c W0, P x ∈ DescendedBasicLattice c W0),
  OpHyp D c W0 n 𝔞 cc → AdExt D γ hγ a → IsPermV D W0 γ hγ P →
  (∀ u, u ∈ LevelSubgroup D n cc ↔ gA D a γ u ∈ LevelSubgroup D n cc) →
  (∀ v ∈ LevelSubgroup D n cc, inverseNebentypus D c n 𝔞 (gA D a γ v) = inverseNebentypus D c n 𝔞 v) →
  (∀ v ∈ LevelSubgroup D n cc, ∀ x ∈ DescendedBasicLattice c W0, P (WeylModulePadicRepresentation (WFb W0) (pPart D v) x) = WeylModulePadicRepresentation (WFb W0) (pPart D (gA D a γ v)) (P x)) →
  ∃ φ, IsGalOpAP D c W0 n 𝔞 cc γ hγ' a P hP φ
def AdUniqEx : Prop := ∀ (B : Base) (D : Datum B) (γ : AbsGaloisRat) (hγ : GalK D γ), (∃ a, AdExt D γ hγ a) ∧ ∀ a a', AdExt D γ hγ a → AdExt D γ hγ a' → a = a'
def PermUniqEx : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (γ : AbsGaloisRat) (hγ : GalK D γ),
  (∃ P, IsPermV D W0 γ hγ P ∧ ∀ x ∈ DescendedBasicLattice c W0, P x ∈ DescendedBasicLattice c W0) ∧ ∀ P P', IsPermV D W0 γ hγ P → IsPermV D W0 γ hγ P' → P = P'
def GalStab : Prop := ∀ (B : Base) (D : Datum B) (n cc : ℕ) (γ : AbsGaloisRat) (hγ : GalK D γ) a, AdExt D γ hγ a →
  (∀ u ∈ LevelSubgroup D n cc, gA D a γ u ∈ LevelSubgroup D n cc) → ∀ u, u ∈ LevelSubgroup D n cc ↔ gA D a γ u ∈ LevelSubgroup D n cc
def GaloisInvariantInverseNebentypus : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)), OpenId 𝔞 → ∃ c0, ∀ cc ≥ c0,
  ∀ (γ : AbsGaloisRat) (hγ : GalK D γ) a, AdExt D γ hγ a → (∀ u ∈ LevelSubgroup D n cc, gA D a γ u ∈ LevelSubgroup D n cc) →
    ∀ v ∈ LevelSubgroup D n cc, inverseNebentypus D c n 𝔞 (gA D a γ v) = inverseNebentypus D c n 𝔞 v
def GalVRep : Prop := ∀ (B : Base) (D : Datum B) (W0 : BasicWeightData D) (γ : AbsGaloisRat) (hγ : GalK D γ) a P (v : FiniteAdelicGL₁₁ D), AdExt D γ hγ a →
  IsPermV D W0 γ hγ P → ∀ x, P (WeylModulePadicRepresentation (WFb W0) (pPart D v) x) = WeylModulePadicRepresentation (WFb W0) (pPart D (gA D a γ v)) (P x)
def GaloisOperatorsOfInvariance : Prop := GalCore → AdUniqEx → PermUniqEx → GalStab → GaloisInvariantInverseNebentypus → GalVRep → GaloisOperatorsExistAllBases
def EUnif : Prop := ∀ (B : Base) (D : Datum B) (j : Fin D.r) (n : ℕ) (w : RamanujanSelberg.Pl D.K), PlaceLiesAbove w (D.q j n) →
  (∃ e : (D.q j n).adicCompletion D.F →+* w.adicCompletion D.K, ∀ x : D.F, e (algebraMap D.F _ x) = baseToCompletion (D := D) w x) ∧
  ∀ e e' : (D.q j n).adicCompletion D.F →+* w.adicCompletion D.K, (∀ x : D.F, e (algebraMap D.F _ x) = baseToCompletion (D := D) w x) →
    (∀ x : D.F, e' (algebraMap D.F _ x) = baseToCompletion (D := D) w x) → Valued.v (e (D.unif j n)) < 1 ∧ e (D.unif j n) = e' (D.unif j n)
def PositiveOperatorsOfUniformiser : Prop := EUnif → PositiveOperatorsExistAllBases
end ArtinGalois.Fam
