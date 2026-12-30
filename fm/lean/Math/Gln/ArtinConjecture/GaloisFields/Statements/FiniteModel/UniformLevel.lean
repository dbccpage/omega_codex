import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.LimitIsomorphism
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
section fmo

open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

abbrev aI (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (I : ℕ → Ideal (chS f).range) (m : ℕ) : Ideal (LevelWeightDiamondAlgebra D c n) :=
  (I m).comap (chS f).rangeRestrict

def levelQuotientEquiv (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (I : ℕ → Ideal (chS f).range) (m : ℕ) :
    LevelWeightDiamondAlgebra D c n ⧸ aI f I m ≃+* (chS f).range ⧸ I m :=
  RingEquiv.ofBijective (Ideal.quotientMap (I m) (chS f).rangeRestrict le_rfl)
    ⟨Ideal.quotientMap_injective, Ideal.quotientMap_surjective (RingHom.rangeRestrict_surjective _)⟩

def toLevelQuotient (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (I : ℕ → Ideal (chS f).range) (m : ℕ) : (chS f).range →+* LevelWeightDiamondAlgebra D c n ⧸ aI f I m :=
  (levelQuotientEquiv f I m).symm.toRingHom.comp (Ideal.Quotient.mk (I m))

abbrev CoefficientModuleCochains (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ) := FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)

def InvertibleOperatorFamily {W0 : BasicWeightData D} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {cc : ℕ}
    (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc))
    (ψP : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc)) :
    InvertibleOperatorIndex D n → (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))
  | Sum.inl w => cochainMapOfHom D (ψU w)
  | Sum.inr w => cochainMapOfHom D (ψP w (B.b + 1))

def NilpotentOperatorFamily {W0 : BasicWeightData D} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {cc : ℕ}
    (ψP : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc))
    (ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc)) :
    NilpotentOperatorIndex D n → (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))
  | Sum.inl (w, i) => ((-1 : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ^ i.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
        (((i.val * (i.val - 1) / 2 : ℕ) : ℤ) - ((i.val * B.b : ℕ) : ℤ))) • cochainMapOfHom D (ψP w i.val) -
      (((-1 : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ^ i.val * (Nat.choose (B.b + 1) i.val : LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) •
        𝟙 (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)))
  | Sum.inr (w, i) => ((-1 : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ^ i.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
        ((i.val * (i.val + 1) / 2 : ℕ) : ℤ)) • cochainMapOfHom D (ψM w i.val) -
      ((Nat.choose B.b i.val : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) • cochainMapOfHom D (ψP w (B.b + 1)))

def HasOperatorPropertiesAt (W0 : BasicWeightData D) (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n))
    (cc : ℕ) (ψT : PlaceOutsideLevel D n → Fin D.N → (CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc))
    (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc))
    (ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc)) : Prop :=
  (∀ w i, IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 (i.val + 1) (ψT w i)) ∧
  (∀ w, IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 (πU w) (normalizedActionOnCoefficients D c W0 n 𝔞 w.1 (πU w)) (ψU w)) ∧
  (∀ w (i : ℕ), i ≤ B.b + 1 → IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) (ψP w i)) ∧
  (∀ w (i : ℕ), i ≤ B.b → IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) (ψM w i))

def MatchT (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)) (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K)
    (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ) : Prop :=
  ∃ (ψT : PlaceOutsideLevel D n → Fin D.N → (CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc))
    (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc))
    (ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc)),
    HasOperatorPropertiesAt W0 πU 𝔞 cc ψT ψU ψP ψM ∧
    Matches (C.base n (Ideal.Quotient.mk 𝔞)) (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) (InvertibleOperatorIndex D n) (NilpotentOperatorIndex D n)
      (InvertibleOperatorFamily ψU ψP) (NilpotentOperatorFamily ψP ψM) (PlaceOutsideLevel D n × Fin D.N)
      (fun ω => C.opA n 𝔞 _ (C.opT_isChain n (T D c n ω.1 (ω.2.val + 1)))) (fun ω => cochainMapOfHom D (ψT ω.1 ω.2))

end fmo
section fmo2

open DworkFamily.St (Ql)
section zc
variable {R A : Type} [CommRing R] [CommRing A] {rkZ : ℕ → ℕ}
def BaseChangedMatrixComplex (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) A) (hdd : ∀ i, dZ (i + 1) * dZ i = 0) (φ : A →+* R) :
    CochainComplex (ModuleCat R) ℕ :=
  toCC rkZ (fun i => (dZ i).map φ) (fun i => by rw [← Matrix.map_mul, hdd i, Matrix.map_zero _ (map_zero φ)])
def BaseChangedMatrixComplexHom (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) A) (hdd : ∀ i, dZ (i + 1) * dZ i = 0) (φ : A →+* R)
    (t : ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) A) (ht : IsCM dZ dZ t) : BaseChangedMatrixComplex dZ hdd φ ⟶ BaseChangedMatrixComplex dZ hdd φ :=
  toCCHom _ _ _ (fun i => (t i).map φ) (IsCM.map ht φ)
end zc

set_option maxHeartbeats 800000 in
def UniformLevelOperators : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)),
  D.Neat → D.LevelSupportedAwayFromP → C.Spec2 W0 → ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → χ.Lev n → RamanujanSelberg.IsCuspForm φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f →
    (∀ a : (chS f).range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : (chS f).range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal (chS f).range, (∀ (m : ℕ) (a : (chS f).range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite ((chS f).range ⧸ I m)) →
    (∀ s : ℕ → (chS f).range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    (∀ m, IsOpenLevelIdeal n (aI f I m)) →
    ∃ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) ∧
      ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ m, MatchT W0 C πU n (aI f I m) cc

set_option maxHeartbeats 800000 in
def NaturalFiniteModelFibres : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)),
  D.Neat → D.LevelSupportedAwayFromP → C.Spec2 W0 → ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → χ.Lev n → RamanujanSelberg.IsCuspForm φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f →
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
        (tZ : PlaceOutsideLevel D n × Fin D.N → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) (chS f).range)
        (huZ : ∀ j, IsCM dZ dZ (uZ j)) (hnZ : ∀ k, IsCM dZ dZ (nZ k)) (htZ : ∀ t, IsCM dZ dZ (tZ t)),
        (∃ m0, ∀ i, m0 < i → rkZ i = 0) ∧
        (∀ x y : (InvertibleOperatorIndex D n ⊕ NilpotentOperatorIndex D n) ⊕ (PlaceOutsideLevel D n × Fin D.N),
          ChainHomotopic dZ (fun i => Sum.elim (Sum.elim uZ nZ) tZ x i * Sum.elim (Sum.elim uZ nZ) tZ y i)
            (fun i => Sum.elim (Sum.elim uZ nZ) tZ y i * Sum.elim (Sum.elim uZ nZ) tZ x i)) ∧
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
            ∀ t, Nonempty (Homotopy (cochainMapOfHom D (ψT t.1 t.2) ≫ G) (G ≫ BaseChangedMatrixComplexHom dZ hdd (toLevelQuotient f I m) (tZ t) (htZ t)))) ∧
        ∃ e : ∀ i, MatrixComplexCohomology (fun i => (dZ i).map (chS f).range.subtype) i ≃ₗ[Ql B.p] TwistedPadicCohomology W0 f cc i,
          ∀ i, (∀ (j : InvertibleOperatorIndex D n) (z : MatrixComplexCohomology (fun i => (dZ i).map (chS f).range.subtype) i),
              e i (cohomologyMapOfChainMap ((huZ j).map (chS f).range.subtype) i z) = Uop o i j (e i z)) ∧
            (∀ (k : NilpotentOperatorIndex D n) (z : MatrixComplexCohomology (fun i => (dZ i).map (chS f).range.subtype) i),
              e i (cohomologyMapOfChainMap ((hnZ k).map (chS f).range.subtype) i z) = Nop o i k (e i z)) ∧
            ∀ (w : PlaceOutsideLevel D n) (j : Fin D.N) (z : MatrixComplexCohomology (fun i => (dZ i).map (chS f).range.subtype) i),
              e i (cohomologyMapOfChainMap ((htZ (w, j)).map (chS f).range.subtype) i z) = cohomologyEndomorphism i (cochainMapOfHom D (o.T w j)) (e i z)

end fmo2
def FiniteModelOfUniformLevel : Prop := UniformLevelOperators → NaturalFiniteModelFibres → FinModelO
end ArtinGalois.Fam
