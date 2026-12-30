import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.FiniteModel
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.NormalisedLeviOperators
namespace ArtinSoluble.L.PatchedFamilies
open CategoryTheory ArtinGalois.Fam
variable {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J} {W0 : BasicWeightData D}

structure Summand (C : Cx D c (RamifiedHeckeFunction D c W0)) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ) : Type where
  one_le : 1 ≤ cc
  tw : TwAt D c W0 n 𝔞 cc
  i : C.base n (Ideal.Quotient.mk 𝔞) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)
  r : LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ C.base n (Ideal.Quotient.mk 𝔞)
  ir : Nonempty (Homotopy (i ≫ r) (𝟙 _))
  top : ∀ (w : PlaceOutsideLevel D n) (k : Fin D.N) (ψ : CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc),
    IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 (k.val + 1) ψ →
    Nonempty (Homotopy (C.opA n 𝔞 _ (C.opT_isChain n (ArtinGalois.Fam.T D c n w (k.val + 1))) ≫ i) (i ≫ cochainMapOfHom D ψ))
  uw : ∀ w, D.LiesAbovePlaceSet₂ D.P w → ∀ π (ψ : CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc),
    IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w π (normalizedActionOnCoefficients D c W0 n 𝔞 w π) ψ →
    ∃ u : HomotopyEquiv (C.base n (Ideal.Quotient.mk 𝔞)) (C.base n (Ideal.Quotient.mk 𝔞)),
      Nonempty (Homotopy (u.hom ≫ i) (i ≫ cochainMapOfHom D ψ))

end ArtinSoluble.L.PatchedFamilies
