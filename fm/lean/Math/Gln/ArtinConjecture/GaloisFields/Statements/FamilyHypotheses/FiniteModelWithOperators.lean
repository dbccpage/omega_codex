import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.OperatorComparisonModel
import Gln.ArtinConjecture.GaloisFields.Families.FiniteModel.GaloisUniformLevel
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B}

abbrev FiniteModelOperatorIndex (D : Datum B) (n : ℕ) : Type := (PlaceOutsideLevel D n × Fin D.N) ⊕ (PlusOperatorIndex D n ⊕ MinusOperatorIndex D n)

def indexedChainOperator {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {cc : ℕ}
    (ψT : PlaceOutsideLevel D n → Fin D.N → (CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc))
    (ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc)) :
    FiniteModelOperatorIndex D n → (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))
  | Sum.inl a => cochainMapOfHom D (ψT a.1 a.2)
  | Sum.inr (Sum.inl p) => cochainMapOfHom D (ψP p.1.1 p.1.2)
  | Sum.inr (Sum.inr p) => cochainMapOfHom D (ψM p.1.1 p.1.2)

set_option maxHeartbeats 800000 in
def NaturalFiniteModelLeviOperators : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D),
  D.Neat → D.LevelSupportedAwayFromP → ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → χ.Lev n → EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) →
    (∀ a : (chS f).range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : (chS f).range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal (chS f).range, (∀ (m : ℕ) (a : (chS f).range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite ((chS f).range ⧸ I m)) →
    (∀ s : ℕ → (chS f).range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    (∀ m, IsOpenLevelIdeal n (aI f I m)) →
    ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
      ∃ c1 : ℕ, ∀ cc, c1 ≤ cc → ∀ (o : LevelOperatorChoice W0 f cc πU),
      ∃ (rkZ : ℕ → ℕ)
        (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) (chS f).range)
        (hdd : ∀ i, dZ (i + 1) * dZ i = 0)
        (uZ : InvertibleOperatorIndex D n → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) (chS f).range)
        (nZ : NilpotentOperatorIndex D n → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) (chS f).range)
        (tZ : FiniteModelOperatorIndex D n → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) (chS f).range)
        (huZ : ∀ j, IsCM dZ dZ (uZ j)) (hnZ : ∀ k, IsCM dZ dZ (nZ k)) (htZ : ∀ t, IsCM dZ dZ (tZ t)),
        (∃ m0, ∀ i, m0 < i → rkZ i = 0) ∧
        (∀ (x : InvertibleOperatorIndex D n ⊕ NilpotentOperatorIndex D n) (y : (InvertibleOperatorIndex D n ⊕ NilpotentOperatorIndex D n) ⊕ FiniteModelOperatorIndex D n),
          ChainHomotopic dZ (fun i => Sum.elim uZ nZ x i * Sum.elim (Sum.elim uZ nZ) tZ y i)
            (fun i => Sum.elim (Sum.elim uZ nZ) tZ y i * Sum.elim uZ nZ x i)) ∧
        (∀ m (ψT : PlaceOutsideLevel D n → Fin D.N → (CoefficientModuleCochains W0 n (aI f I m) cc ⟶ CoefficientModuleCochains W0 n (aI f I m) cc))
          (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (CoefficientModuleCochains W0 n (aI f I m) cc ⟶ CoefficientModuleCochains W0 n (aI f I m) cc))
          (ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (CoefficientModuleCochains W0 n (aI f I m) cc ⟶ CoefficientModuleCochains W0 n (aI f I m) cc)),
          HasOperatorPropertiesAt W0 πU (aI f I m) cc ψT ψU ψP ψM →
          ∃ G : LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aI f I m) cc) ⟶ BaseChangedMatrixComplex dZ hdd (toLevelQuotient f I m),
            (∀ i, Function.Bijective (HomologicalComplex.homologyMap G i).hom) ∧
            (∀ j i, HomologicalComplex.homologyMap (InvertibleOperatorFamily ψU ψP j ≫ G) i =
              HomologicalComplex.homologyMap (G ≫ BaseChangedMatrixComplexHom dZ hdd (toLevelQuotient f I m) (uZ j) (huZ j)) i) ∧
            (∀ k i, HomologicalComplex.homologyMap (NilpotentOperatorFamily ψP ψM k ≫ G) i =
              HomologicalComplex.homologyMap (G ≫ BaseChangedMatrixComplexHom dZ hdd (toLevelQuotient f I m) (nZ k) (hnZ k)) i) ∧
            ∀ t, Nonempty (Homotopy (indexedChainOperator ψT ψP ψM t ≫ G) (G ≫ BaseChangedMatrixComplexHom dZ hdd (toLevelQuotient f I m) (tZ t) (htZ t)))) ∧
        ∃ e : ∀ i, MatrixComplexCohomology (fun i => (dZ i).map (chS f).range.subtype) i ≃ₗ[Ql B.p] TwistedPadicCohomology W0 f cc i,
          ∀ i, (∀ (j : InvertibleOperatorIndex D n) (z : MatrixComplexCohomology (fun i => (dZ i).map (chS f).range.subtype) i),
              e i (cohomologyMapOfChainMap ((huZ j).map (chS f).range.subtype) i z) = Uop o i j (e i z)) ∧
            (∀ (k : NilpotentOperatorIndex D n) (z : MatrixComplexCohomology (fun i => (dZ i).map (chS f).range.subtype) i),
              e i (cohomologyMapOfChainMap ((hnZ k).map (chS f).range.subtype) i z) = Nop o i k (e i z)) ∧
            (∀ (w : PlaceOutsideLevel D n) (j : Fin D.N) (z : MatrixComplexCohomology (fun i => (dZ i).map (chS f).range.subtype) i),
              e i (cohomologyMapOfChainMap ((htZ (Sum.inl (w, j))).map (chS f).range.subtype) i z) = cohomologyEndomorphism i (cochainMapOfHom D (o.T w j)) (e i z)) ∧
            (∀ (p : PlusOperatorIndex D n) (z : MatrixComplexCohomology (fun i => (dZ i).map (chS f).range.subtype) i),
              e i (cohomologyMapOfChainMap ((htZ (Sum.inr (Sum.inl p))).map (chS f).range.subtype) i z) =
                cohomologyEndomorphism i (cochainMapOfHom D (o.P p.1.1 p.1.2)) (e i z)) ∧
            ∀ (p : MinusOperatorIndex D n) (z : MatrixComplexCohomology (fun i => (dZ i).map (chS f).range.subtype) i),
              e i (cohomologyMapOfChainMap ((htZ (Sum.inr (Sum.inr p))).map (chS f).range.subtype) i z) =
                cohomologyEndomorphism i (cochainMapOfHom D (o.M p.1.1 p.1.2)) (e i z)

def LeviFiniteModelOfMatching : Prop := LevMatch → NaturalFiniteModelLeviOperators → FinModelL
end ArtinGalois.Fam
