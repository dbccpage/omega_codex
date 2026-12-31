import Gln.ArtinConjecture.GaloisFields.Families.KonigLemma.HomotopyLimit
import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.FiniteModel
set_option autoImplicit false
open CategoryTheory Matrix ArtinGalois.Fam
noncomputable section
namespace ArtinGaloisProofs.KonigInverseSystem

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n j cc : ℕ} {F : FinMod D c W0 n j cc}
  {C : Cx D c (RamifiedHeckeFunction D c W0)}

theorem operator_preserves_base_reduction {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔞 ≤ 𝔟) (t : ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n))
    (ht : IsChain (C.d n) t) (q : ℕ) (x' : (C.base n (Ideal.Quotient.mk 𝔟)).X q)
    (x : (C.base n (Ideal.Quotient.mk 𝔞)).X q) (hx : IsChainReduction C h q x' x) :
    IsChainReduction C h q (((C.opA n 𝔟 t ht).f q).hom x') (((C.opA n 𝔞 t ht).f q).hom x) :=
  pointwise_of_isMatrixReduction (isMatrixReduction_mulVecLin (t q) (Ideal.Quotient.mk 𝔞) (Ideal.Quotient.mk 𝔟) (fun y => (Ideal.Quotient.factor_mk h y).symm))
    x' x hx

theorem relF {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h𝔞 : aFree D c n j ≤ 𝔞) (h : 𝔞 ≤ 𝔟) (e : FiniteModelRetractData F C 𝔟 (h𝔞.trans h))
    (e' : FiniteModelRetractData F C 𝔞 h𝔞) (hr : e.RedTo h e') (t : ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n))
    (ht : IsChain (C.d n) t) (q : ℕ) (x' : (C.base n (Ideal.Quotient.mk 𝔟)).X q)
    (x : (C.base n (Ideal.Quotient.mk 𝔞)).X q) (hx : IsChainReduction C h q x' x) :
    IsReductionOfBaseChange (rk := F.rk) (d := F.d) (dd := F.dd) h (Ideal.Quotient.factor h𝔞) (Ideal.Quotient.factor (h𝔞.trans h)) q
      (((C.opA n 𝔟 t ht ≫ e.i).f q).hom x') (((C.opA n 𝔞 t ht ≫ e'.i).f q).hom x) :=
  hr.1 q _ _ (operator_preserves_base_reduction h t ht q x' x hx)

theorem relG {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h𝔞 : aFree D c n j ≤ 𝔞) (h : 𝔞 ≤ 𝔟) (e : FiniteModelRetractData F C 𝔟 (h𝔞.trans h))
    (e' : FiniteModelRetractData F C 𝔞 h𝔞) (hr : e.RedTo h e')
    (ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔟 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔟 cc))
    (ψ' : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))
    (hψ : ∀ q y' y, IsCochainReduction W0 cc h q y' y → IsCochainReduction W0 cc h q (((cochainMapOfHom D ψ).f q).hom y') (((cochainMapOfHom D ψ').f q).hom y))
    (q : ℕ) (x' : (C.base n (Ideal.Quotient.mk 𝔟)).X q)
    (x : (C.base n (Ideal.Quotient.mk 𝔞)).X q) (hx : IsChainReduction C h q x' x) :
    IsReductionOfBaseChange (rk := F.rk) (d := F.d) (dd := F.dd) h (Ideal.Quotient.factor h𝔞) (Ideal.Quotient.factor (h𝔞.trans h)) q
      (((e.i ≫ F.a 𝔟 (h𝔞.trans h) ≫ cochainMapOfHom D ψ ≫ F.b 𝔟 (h𝔞.trans h)).f q).hom x')
      (((e'.i ≫ F.a 𝔞 h𝔞 ≫ cochainMapOfHom D ψ' ≫ F.b 𝔞 h𝔞).f q).hom x) :=
  F.rb 𝔞 𝔟 h𝔞 h q _ _ (hψ q _ _ (F.ra 𝔞 𝔟 h𝔞 h q _ _ (hr.1 q x' x hx)))

end ArtinGaloisProofs.KonigInverseSystem
