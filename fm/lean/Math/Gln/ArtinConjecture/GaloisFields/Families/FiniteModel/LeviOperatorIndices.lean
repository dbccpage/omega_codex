import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.FiniteModelWithOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteModelLeviOperatorIndices
open ArtinGalois.Fam
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B}

def indexedOperator {W0 : BasicWeightData D} (C : Cx D c (RamifiedHeckeFunction D c W0)) (n : ℕ) :
    FiniteModelOperatorIndex D n → ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n) :=
  Sum.elim (fun a : PlaceOutsideLevel D n × Fin D.N => C.opT n (T D c n a.1 (a.2.val + 1)))
    (Sum.elim (fun p : PlusOperatorIndex D n => C.opL n p.1.1.1 true p.1.2) (fun p : MinusOperatorIndex D n => C.opL n p.1.1.1 false p.1.2))

theorem opYLc {W0 : BasicWeightData D} (C : Cx D c (RamifiedHeckeFunction D c W0)) (n : ℕ) : ∀ t : FiniteModelOperatorIndex D n, IsChain (C.d n) (indexedOperator C n t)
  | Sum.inl a => C.opT_isChain n (T D c n a.1 (a.2.val + 1))
  | Sum.inr (Sum.inl p) => C.opLc n p.1.1.1 true p.1.2
  | Sum.inr (Sum.inr p) => C.opLc n p.1.1.1 false p.1.2

def MatchL (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0))
    (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ) : Prop :=
  ∃ (ψT : PlaceOutsideLevel D n → Fin D.N → (CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc))
    (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc))
    (ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc)),
    HasOperatorPropertiesAt W0 πU 𝔞 cc ψT ψU ψP ψM ∧
    Matches (C.base n (Ideal.Quotient.mk 𝔞)) (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) (InvertibleOperatorIndex D n) (NilpotentOperatorIndex D n)
      (InvertibleOperatorFamily ψU ψP) (NilpotentOperatorFamily ψP ψM) (FiniteModelOperatorIndex D n) (fun t => C.opA n 𝔞 (indexedOperator C n t) (opYLc C n t)) (indexedChainOperator ψT ψP ψM)

end ArtinGaloisProofs.FiniteModelLeviOperatorIndices
