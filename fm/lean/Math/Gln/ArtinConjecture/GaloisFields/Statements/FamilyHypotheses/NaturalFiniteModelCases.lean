import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.NaturalFiniteModel
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)

set_option maxHeartbeats 800000 in
def NaturalFiniteModelFinOrder : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p), χ.δ = 1 →
    IsOfFinOrder χ.μ → EvS χ 0 f0 →
    (∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : f0.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal f0.range, (∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite (f0.range ⧸ I m)) →
    (∀ s : ℕ → f0.range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    ∃ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) ∧
      Finite (InvertibleOperatorIndex D 0) ∧ Finite (NilpotentOperatorIndex D 0) ∧
      ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ (o : OperatorChoiceAtLevel W0 f0 cc πU),
      ∃ (rkZ : ℕ → ℕ) (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) f0.range)
        (uZ : InvertibleOperatorIndex D 0 → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) f0.range)
        (nZ : NilpotentOperatorIndex D 0 → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) f0.range)
        (tZ : PlaceOutsideLevel D 0 × Fin D.N → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) f0.range)
        (huZ : ∀ j, IsCM dZ dZ (uZ j)) (hnZ : ∀ k, IsCM dZ dZ (nZ k)) (htZ : ∀ t, IsCM dZ dZ (tZ t)),
        (∀ i, dZ (i + 1) * dZ i = 0) ∧ (∃ m0, ∀ i, m0 < i → rkZ i = 0) ∧
        (∀ x y : (InvertibleOperatorIndex D 0 ⊕ NilpotentOperatorIndex D 0) ⊕ (PlaceOutsideLevel D 0 × Fin D.N),
          ChainHomotopic dZ (fun i => Sum.elim (Sum.elim uZ nZ) tZ x i * Sum.elim (Sum.elim uZ nZ) tZ y i)
            (fun i => Sum.elim (Sum.elim uZ nZ) tZ y i * Sum.elim (Sum.elim uZ nZ) tZ x i)) ∧
        (∀ m, ∃ (F : ∀ i, Matrix (Fin (rkZ i)) (Fin (C.rk 0 i)) (f0.range ⧸ I m))
            (hF : IsCM (fun i => ((C.d 0 i).map f0.rangeRestrict).map (Ideal.Quotient.mk (I m)))
              (fun i => (dZ i).map (Ideal.Quotient.mk (I m))) F),
          (∀ i, Function.Injective (cohomologyMapOfChainMap hF i) ∧
            LinearMap.range (cohomologyMapOfChainMap hF i) = (⨅ j, fittingInvertiblePart (cohomologyMapOfChainMap ((huZ j).map (Ideal.Quotient.mk (I m))) i)) ⊓
              ⨅ k, fittingNilpotentPart (cohomologyMapOfChainMap ((hnZ k).map (Ideal.Quotient.mk (I m))) i)) ∧
          ∀ t : PlaceOutsideLevel D 0 × Fin D.N,
            MatrixFamiliesHomotopic (fun i => ((C.d 0 i).map f0.rangeRestrict).map (Ideal.Quotient.mk (I m)))
              (fun i => (dZ i).map (Ideal.Quotient.mk (I m)))
              (fun i => F i * ((C.opT 0 (T D c 0 t.1 (t.2.val + 1)) i).map f0.rangeRestrict).map
                (Ideal.Quotient.mk (I m)))
              (fun i => (tZ t i).map (Ideal.Quotient.mk (I m)) * F i)) ∧
        ∃ e : ∀ i, MatrixComplexCohomology (fun i => (dZ i).map f0.range.subtype) i ≃ₗ[Ql B.p] TwistedCohomologyAtPoint W0 f0 cc i,
          ∀ i, (∀ (j : InvertibleOperatorIndex D 0) (z : MatrixComplexCohomology (fun i => (dZ i).map f0.range.subtype) i),
              e i (cohomologyMapOfChainMap ((huZ j).map f0.range.subtype) i z) = InvertibleOperatorFamilyAtLevel o i j (e i z)) ∧
            (∀ (k : NilpotentOperatorIndex D 0) (z : MatrixComplexCohomology (fun i => (dZ i).map f0.range.subtype) i),
              e i (cohomologyMapOfChainMap ((hnZ k).map f0.range.subtype) i z) = TopNilpotentOperatorFamily o i k (e i z)) ∧
            ∀ (w : PlaceOutsideLevel D 0) (j : Fin D.N) (z : MatrixComplexCohomology (fun i => (dZ i).map f0.range.subtype) i),
              e i (cohomologyMapOfChainMap ((htZ (w, j)).map f0.range.subtype) i z) = twistedCohomologyEnd i (cochainMapOfHom D (o.T w j)) (e i z)

set_option maxHeartbeats 800000 in
def NaturalFiniteModelCaseRZero : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p), χ.δ = 1 →
    (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) → EvS χ 0 f0 →
    (∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : f0.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal f0.range, (∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite (f0.range ⧸ I m)) →
    (∀ s : ℕ → f0.range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    ∃ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) ∧
      Finite (InvertibleOperatorIndex D 0) ∧ Finite (NilpotentOperatorIndex D 0) ∧
      ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ (o : OperatorChoiceAtLevel W0 f0 cc πU),
      ∃ (rkZ : ℕ → ℕ) (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) f0.range)
        (uZ : InvertibleOperatorIndex D 0 → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) f0.range)
        (nZ : NilpotentOperatorIndex D 0 → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) f0.range)
        (tZ : PlaceOutsideLevel D 0 × Fin D.N → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) f0.range)
        (huZ : ∀ j, IsCM dZ dZ (uZ j)) (hnZ : ∀ k, IsCM dZ dZ (nZ k)) (htZ : ∀ t, IsCM dZ dZ (tZ t)),
        (∀ i, dZ (i + 1) * dZ i = 0) ∧ (∃ m0, ∀ i, m0 < i → rkZ i = 0) ∧
        (∀ x y : (InvertibleOperatorIndex D 0 ⊕ NilpotentOperatorIndex D 0) ⊕ (PlaceOutsideLevel D 0 × Fin D.N),
          ChainHomotopic dZ (fun i => Sum.elim (Sum.elim uZ nZ) tZ x i * Sum.elim (Sum.elim uZ nZ) tZ y i)
            (fun i => Sum.elim (Sum.elim uZ nZ) tZ y i * Sum.elim (Sum.elim uZ nZ) tZ x i)) ∧
        (∀ m, ∃ (F : ∀ i, Matrix (Fin (rkZ i)) (Fin (C.rk 0 i)) (f0.range ⧸ I m))
            (hF : IsCM (fun i => ((C.d 0 i).map f0.rangeRestrict).map (Ideal.Quotient.mk (I m)))
              (fun i => (dZ i).map (Ideal.Quotient.mk (I m))) F),
          (∀ i, Function.Injective (cohomologyMapOfChainMap hF i) ∧
            LinearMap.range (cohomologyMapOfChainMap hF i) = (⨅ j, fittingInvertiblePart (cohomologyMapOfChainMap ((huZ j).map (Ideal.Quotient.mk (I m))) i)) ⊓
              ⨅ k, fittingNilpotentPart (cohomologyMapOfChainMap ((hnZ k).map (Ideal.Quotient.mk (I m))) i)) ∧
          ∀ t : PlaceOutsideLevel D 0 × Fin D.N,
            MatrixFamiliesHomotopic (fun i => ((C.d 0 i).map f0.rangeRestrict).map (Ideal.Quotient.mk (I m)))
              (fun i => (dZ i).map (Ideal.Quotient.mk (I m)))
              (fun i => F i * ((C.opT 0 (T D c 0 t.1 (t.2.val + 1)) i).map f0.rangeRestrict).map
                (Ideal.Quotient.mk (I m)))
              (fun i => (tZ t i).map (Ideal.Quotient.mk (I m)) * F i)) ∧
        ∃ e : ∀ i, MatrixComplexCohomology (fun i => (dZ i).map f0.range.subtype) i ≃ₗ[Ql B.p] TwistedCohomologyAtPoint W0 f0 cc i,
          ∀ i, (∀ (j : InvertibleOperatorIndex D 0) (z : MatrixComplexCohomology (fun i => (dZ i).map f0.range.subtype) i),
              e i (cohomologyMapOfChainMap ((huZ j).map f0.range.subtype) i z) = InvertibleOperatorFamilyAtLevel o i j (e i z)) ∧
            (∀ (k : NilpotentOperatorIndex D 0) (z : MatrixComplexCohomology (fun i => (dZ i).map f0.range.subtype) i),
              e i (cohomologyMapOfChainMap ((hnZ k).map f0.range.subtype) i z) = TopNilpotentOperatorFamily o i k (e i z)) ∧
            ∀ (w : PlaceOutsideLevel D 0) (j : Fin D.N) (z : MatrixComplexCohomology (fun i => (dZ i).map f0.range.subtype) i),
              e i (cohomologyMapOfChainMap ((htZ (w, j)).map f0.range.subtype) i z) = twistedCohomologyEnd i (cochainMapOfHom D (o.T w j)) (e i z)

set_option maxHeartbeats 800000 in
def LevelZeroNaturalModelFinOrder : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p), χ.δ = 1 →
    IsOfFinOrder χ.μ → EvS χ 0 f0 →
    (∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : f0.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal f0.range, (∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite (f0.range ⧸ I m)) →
    (∀ s : ℕ → f0.range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
      ∃ c1 : ℕ, ∀ cc, c1 ≤ cc → ∀ (o : OperatorChoiceAtLevel W0 f0 cc πU),
      ∃ (rkZ : ℕ → ℕ)
        (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) f0.range)
        (hdd : ∀ i, dZ (i + 1) * dZ i = 0)
        (uZ : InvertibleOperatorIndex D 0 → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) f0.range)
        (nZ : NilpotentOperatorIndex D 0 → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) f0.range)
        (tZ : PlaceOutsideLevel D 0 × Fin D.N → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) f0.range)
        (huZ : ∀ j, IsCM dZ dZ (uZ j)) (hnZ : ∀ k, IsCM dZ dZ (nZ k)) (htZ : ∀ t, IsCM dZ dZ (tZ t)),
        (∃ m0, ∀ i, m0 < i → rkZ i = 0) ∧
        (∀ x y : (InvertibleOperatorIndex D 0 ⊕ NilpotentOperatorIndex D 0) ⊕ (PlaceOutsideLevel D 0 × Fin D.N),
          ChainHomotopic dZ (fun i => Sum.elim (Sum.elim uZ nZ) tZ x i * Sum.elim (Sum.elim uZ nZ) tZ y i)
            (fun i => Sum.elim (Sum.elim uZ nZ) tZ y i * Sum.elim (Sum.elim uZ nZ) tZ x i)) ∧
        (∀ m (ψT : PlaceOutsideLevel D 0 → Fin D.N → (CoefficientModuleCochains W0 0 (comapOpenIdeal f0 I m) cc ⟶ CoefficientModuleCochains W0 0 (comapOpenIdeal f0 I m) cc))
          (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (CoefficientModuleCochains W0 0 (comapOpenIdeal f0 I m) cc ⟶ CoefficientModuleCochains W0 0 (comapOpenIdeal f0 I m) cc))
          (ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ 0) w} → ℕ → (CoefficientModuleCochains W0 0 (comapOpenIdeal f0 I m) cc ⟶ CoefficientModuleCochains W0 0 (comapOpenIdeal f0 I m) cc)),
          HasOperatorPropertiesAt W0 πU (comapOpenIdeal f0 I m) cc ψT ψU ψP ψM →
          ∃ G : LevelCochainComplex₃ D (LevelSubgroup D 0 cc) (coefficientModuleRep D c W0 0 (comapOpenIdeal f0 I m) cc) ⟶ BaseChangedMatrixComplex dZ hdd (rangeToQuotComapOpenIdeal f0 I m),
            (∀ i, Function.Bijective (HomologicalComplex.homologyMap G i).hom) ∧
            (∀ j i, HomologicalComplex.homologyMap (InvertibleOperatorFamily ψU ψP j ≫ G) i =
              HomologicalComplex.homologyMap (G ≫ BaseChangedMatrixComplexHom dZ hdd (rangeToQuotComapOpenIdeal f0 I m) (uZ j) (huZ j)) i) ∧
            (∀ k i, HomologicalComplex.homologyMap (NilpotentOperatorFamily ψP ψM k ≫ G) i =
              HomologicalComplex.homologyMap (G ≫ BaseChangedMatrixComplexHom dZ hdd (rangeToQuotComapOpenIdeal f0 I m) (nZ k) (hnZ k)) i) ∧
            ∀ t, Nonempty (Homotopy (cochainMapOfHom D (ψT t.1 t.2) ≫ G) (G ≫ BaseChangedMatrixComplexHom dZ hdd (rangeToQuotComapOpenIdeal f0 I m) (tZ t) (htZ t)))) ∧
        ∃ e : ∀ i, MatrixComplexCohomology (fun i => (dZ i).map f0.range.subtype) i ≃ₗ[Ql B.p] TwistedCohomologyAtPoint W0 f0 cc i,
          ∀ i, (∀ (j : InvertibleOperatorIndex D 0) (z : MatrixComplexCohomology (fun i => (dZ i).map f0.range.subtype) i),
              e i (cohomologyMapOfChainMap ((huZ j).map f0.range.subtype) i z) = InvertibleOperatorFamilyAtLevel o i j (e i z)) ∧
            (∀ (k : NilpotentOperatorIndex D 0) (z : MatrixComplexCohomology (fun i => (dZ i).map f0.range.subtype) i),
              e i (cohomologyMapOfChainMap ((hnZ k).map f0.range.subtype) i z) = TopNilpotentOperatorFamily o i k (e i z)) ∧
            ∀ (w : PlaceOutsideLevel D 0) (j : Fin D.N) (z : MatrixComplexCohomology (fun i => (dZ i).map f0.range.subtype) i),
              e i (cohomologyMapOfChainMap ((htZ (w, j)).map f0.range.subtype) i z) = twistedCohomologyEnd i (cochainMapOfHom D (o.T w j)) (e i z)

def NaturalModelFinOrderOfMatching : Prop := LevelZeroModelMatchingFinOrder → LevelZeroNaturalModelFinOrder → NaturalFiniteModelFinOrder
def NaturalFiniteModelOfCases : Prop := NaturalFiniteModelFinOrder → NaturalFiniteModelCaseRZero → NaturalFiniteModelLevelZero
end ArtinGalois.Fam
