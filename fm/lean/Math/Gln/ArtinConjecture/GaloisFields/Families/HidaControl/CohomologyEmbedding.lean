import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.FiniteModel
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)

section defs
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

abbrev rangeDifferential (C : Cx D c H) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (i : ℕ) :
    Matrix (Fin (C.rk 0 (i + 1))) (Fin (C.rk 0 i)) f0.range :=
  (C.d 0 i).map f0.rangeRestrict

theorem rangeDifferential_mul_rangeDifferential (C : Cx D c H) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (i : ℕ) : rangeDifferential C f0 (i + 1) * rangeDifferential C f0 i = 0 := by
  rw [rangeDifferential, rangeDifferential, ← Matrix.map_mul, C.dd 0 i, Matrix.map_zero _ (map_zero _)]

abbrev rangeHeckeOperator (C : Cx D c H) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (t : PlaceOutsideLevel D 0 × Fin D.N) (i : ℕ) :
    Matrix (Fin (C.rk 0 i)) (Fin (C.rk 0 i)) f0.range :=
  (C.opT 0 (T D c 0 t.1 (t.2.val + 1)) i).map f0.rangeRestrict

theorem isChainMap_rangeHeckeOperator (C : Cx D c H) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (t : PlaceOutsideLevel D 0 × Fin D.N) :
    IsCM (rangeDifferential C f0) (rangeDifferential C f0) (rangeHeckeOperator C f0 t) := by
  intro i
  simp only [rangeDifferential, rangeHeckeOperator]
  rw [← Matrix.map_mul, ← Matrix.map_mul, C.opT_isChain 0 _ i]

variable (D c) in
def nebentypusInvUnit (u : FiniteAdelicGL₁₁ D) : (LevelWeightDiamondAlgebra D c 0)ˣ :=
  Units.map (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c 0)).toMonoidHom ((ArtinSoluble.Iwasawa.of (A := c.O)).toHomUnits (normDetCharacter D u)⁻¹) *
    (MonoidHom.toHomUnits (M := LevelWeightDiamondAlgebra D c 0) (MonoidAlgebra.of (WeightIwasawaAlgebra D c) (DiamondGroupModPow D 0))) (logLowerBlockDet D 0 u)⁻¹

def IsQuotientAsCoefficientAlgebra (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (I : ℕ → Ideal f0.range) (m : ℕ) {R : Type} [CommRing R] [Algebra c.O R]
    (φR : f0.range →+* R) : Prop :=
  (∀ o : c.O, φR (f0.rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c 0) o)) = algebraMap c.O R o) ∧
    Function.Surjective φR ∧ ∀ a, φR a = 0 ↔ a ∈ I m

abbrev twistedLatticeRep {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam) {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p} (εA : FiniteAdelicGL₁₁ D → f0.rangeˣ) (R : Type) [CommRing R]
    [Algebra c.O R] (φR : f0.range →+* R) (cc : ℕ) :
    Representation R (LevelSubgroup D 0 cc) (MaW D c (WeylModuleLattice (CoeffIntegerSubring c) W) R) :=
  twistedWeightModuleRep D c (WeylModuleLattice (CoeffIntegerSubring c) W) R 0 cc (fun u => Units.map φR.toMonoidHom (εA u))

def weightDiagonalAction {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam) (R : Type) [CommRing R] [Algebra c.O R] (w : RamanujanSelberg.Pl D.K)
    (π : w.adicCompletion D.K) : MaW D c (WeylModuleLattice (CoeffIntegerSubring c) W) R →ₗ[R] MaW D c (WeylModuleLattice (CoeffIntegerSubring c) W) R :=
  if h : (B.p : 𝓞 D.K) ∈ w.asIdeal then
    scAct D (WeylModuleLattice (CoeffIntegerSubring c) W) R (lowestWeightEigenvalue lam ⟨w, h⟩ π)⁻¹ (Classical.epsilon (IsUniformiserDiagonalElement ⟨w, h⟩ π)) else 0

def IsHeckeOpsTwistedLattice {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam) {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p} (εA : FiniteAdelicGL₁₁ D → f0.rangeˣ) (R : Type) [CommRing R]
    [Algebra c.O R] (φR : f0.range →+* R) (cc : ℕ)
    (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K)
    (ψT : PlaceOutsideLevel D 0 → Fin D.N → (FuR D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc) ⟶ FuR D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc)))
    (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} →
      (FuR D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc) ⟶ FuR D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc))) : Prop :=
  (∀ w i, ArtinGalois.Fam.IsTop D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc) w.1 (i.val + 1) (ψT w i)) ∧
    ∀ w, IsUpOperator D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc) w.1 (πU w) (weightDiagonalAction W R w.1 (πU w)) (ψU w)

def algebraicNebentypusPart (χ : Arith D) (u : FiniteAdelicGL₁₁ D) : Ql B.p :=
  ∏ᶠ (i : Fac D) (_ : D.LiesAbovePlaceSet₂ D.P i.1.1),
    i.2.1 (lowerBlockDet D (D.N - 1) (atW D i.1.1 u)) ^ ((χ.m i.tau : ℤ) * if Str D i.1.1 then 1 else -1)

def IsNebentypusData (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (χ : Arith D) (W : LowestWeightDataChoice D (lamOf χ)) (ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ)
    (εA : FiniteAdelicGL₁₁ D → f0.rangeˣ) (cc : ℕ) (U : Subgroup (FiniteAdelicGL₁₁ D))
    (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) : Prop :=
  TwIsAct (WeylModuleLattice (CoeffIntegerSubring c) W) (Ql B.p) (fun u : LevelSubgroup D 0 cc => pPart D u.1) (fun u => ε u.1) ∧
    ArtinGalois.CuspidalCohomologyInputs.Lev D U Uw {w | D.LiesAbovePlaceSet₂ D.S0 w} ∧ U ≤ LevelSubgroup D 0 cc ∧ (∀ u ∈ U, ε u = 1) ∧
    (∀ u, ((εA u : f0.range) : Ql B.p) = (ε u : Ql B.p)) ∧ ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∀ u ∈ LevelSubgroup D 0 cc, (ε u : Ql B.p) * algebraicNebentypusPart χ u ^ s = f0 (nebentypusInvUnit D c u : LevelWeightDiamondAlgebra D c 0)

def CoefficientModuleQuotientIso (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (I : ℕ → Ideal f0.range) (W0 : BasicWeightData D) {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam)
    (εA : FiniteAdelicGL₁₁ D → f0.rangeˣ) (cc m : ℕ) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra c.O R] (φR : f0.range →+* R), IsQuotientAsCoefficientAlgebra f0 I m φR →
    ∃ c1, cc ≤ c1 ∧ ∀ c', c1 ≤ c' →
      ∃ π : MaW D c (WeylModuleLattice (CoeffIntegerSubring c) W) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R, Function.Surjective π ∧
        ∀ u : LevelSubgroup D 0 c', π ∘ₗ twistedLatticeRep W εA R φR c' u =
          twistedWeightModuleRep D c (DescendedBasicLattice c W0) R 0 c'
            (fun u => Units.map φR.toMonoidHom (Units.map f0.rangeRestrict.toMonoidHom (nebentypusInvUnit D c u))) u ∘ₗ π

def UpOperatorsCompatible {W0 : BasicWeightData D} (C : Cx D c (RamifiedHeckeFunction D c W0)) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (I : ℕ → Ideal f0.range)
    {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam) (εA : FiniteAdelicGL₁₁ D → f0.rangeˣ) (cc : ℕ)
    (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K) : Prop :=
  ∀ (m : ℕ) (R : Type) [CommRing R] [Algebra c.O R] (φR : f0.range →+* R), IsQuotientAsCoefficientAlgebra f0 I m φR →
    ∃ ψT ψU, IsHeckeOpsTwistedLattice W εA R φR cc πU ψT ψU ∧
      Matches (BaseChangedMatrixComplex (rangeDifferential C f0) (rangeDifferential_mul_rangeDifferential C f0) φR) (LevelCochainComplex₃ D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc))
        {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} Empty (fun w => cochainMapOfHom D (ψU w)) (fun e => e.elim) (PlaceOutsideLevel D 0 × Fin D.N)
        (fun t => BaseChangedMatrixComplexHom (rangeDifferential C f0) (rangeDifferential_mul_rangeDifferential C f0) φR (rangeHeckeOperator C f0 t) (isChainMap_rangeHeckeOperator C f0 t)) (fun t => cochainMapOfHom D (ψT t.1 t.2))
end defs

set_option maxHeartbeats 800000 in
def NebentypusDataExists : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p), χ.δ = 1 →
    (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) → EvS χ 0 f0 →
    (∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : f0.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal f0.range, (∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite (f0.range ⧸ I m)) →
    (∀ s : ℕ → f0.range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    ∃ (W : LowestWeightDataChoice D (lamOf χ)) (ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ) (εA : FiniteAdelicGL₁₁ D → f0.rangeˣ) (cc : ℕ) (U : Subgroup (FiniteAdelicGL₁₁ D))
      (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))), IsNebentypusData f0 χ W ε εA cc U Uw

set_option maxHeartbeats 800000 in
def LatticeQuotientFibre : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p), χ.δ = 1 →
    (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) → EvS χ 0 f0 →
    (∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : f0.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal f0.range, (∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite (f0.range ⧸ I m)) →
    (∀ s : ℕ → f0.range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    ∀ (W : LowestWeightDataChoice D (lamOf χ)) (ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ) (εA : FiniteAdelicGL₁₁ D → f0.rangeˣ) (cc : ℕ) (U : Subgroup (FiniteAdelicGL₁₁ D))
      (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))), IsNebentypusData f0 χ W ε εA cc U Uw →
      ∀ m, CoefficientModuleQuotientIso f0 I W0 W εA cc m

set_option maxHeartbeats 800000 in
def UpNilpotentOnCochains : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p), χ.δ = 1 →
    (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) → EvS χ 0 f0 →
    (∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : f0.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal f0.range, (∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite (f0.range ⧸ I m)) →
    (∀ s : ℕ → f0.range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    ∀ (W : LowestWeightDataChoice D (lamOf χ)) (ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ) (εA : FiniteAdelicGL₁₁ D → f0.rangeˣ) (cc : ℕ) (U : Subgroup (FiniteAdelicGL₁₁ D))
      (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))), IsNebentypusData f0 χ W ε εA cc U Uw →
      (∀ m, CoefficientModuleQuotientIso f0 I W0 W εA cc m) →
      ∃ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) ∧
        UpOperatorsCompatible C f0 I W εA cc πU

set_option maxHeartbeats 800000 in
def FiniteCochainModel : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p), χ.δ = 1 →
    (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) → EvS χ 0 f0 →
    (∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : f0.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal f0.range, (∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite (f0.range ⧸ I m)) →
    (∀ s : ℕ → f0.range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    ∀ (W : LowestWeightDataChoice D (lamOf χ)) (ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ) (εA : FiniteAdelicGL₁₁ D → f0.rangeˣ) (cc : ℕ) (U : Subgroup (FiniteAdelicGL₁₁ D))
      (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))), IsNebentypusData f0 χ W ε εA cc U Uw →
      ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
      ∃ (rkZ : ℕ → ℕ) (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) f0.range) (hdd : ∀ i, dZ (i + 1) * dZ i = 0)
        (uZ : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) f0.range)
        (tZ : PlaceOutsideLevel D 0 × Fin D.N → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) f0.range)
        (huZ : ∀ j, IsCM dZ dZ (uZ j)) (htZ : ∀ t, IsCM dZ dZ (tZ t)),
        (∃ m0, ∀ i, m0 < i → rkZ i = 0) ∧
        (∀ x y : ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} ⊕ Empty) ⊕ (PlaceOutsideLevel D 0 × Fin D.N),
          ChainHomotopic dZ (fun i => Sum.elim (Sum.elim uZ (fun e => e.elim)) tZ x i * Sum.elim (Sum.elim uZ (fun e => e.elim)) tZ y i)
            (fun i => Sum.elim (Sum.elim uZ (fun e => e.elim)) tZ y i * Sum.elim (Sum.elim uZ (fun e => e.elim)) tZ x i)) ∧
        (∀ (m : ℕ) (R : Type) [CommRing R] [Algebra c.O R] (φR : f0.range →+* R), IsQuotientAsCoefficientAlgebra f0 I m φR →
          ∀ ψT ψU, IsHeckeOpsTwistedLattice W εA R φR cc πU ψT ψU →
          ∃ G : LevelCochainComplex₃ D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc) ⟶ BaseChangedMatrixComplex dZ hdd φR,
            (∀ i, Function.Bijective (HomologicalComplex.homologyMap G i).hom) ∧
            (∀ j i, HomologicalComplex.homologyMap (cochainMapOfHom D (ψU j) ≫ G) i =
              HomologicalComplex.homologyMap (G ≫ BaseChangedMatrixComplexHom dZ hdd φR (uZ j) (huZ j)) i) ∧
            ∀ t, Nonempty (Homotopy (cochainMapOfHom D (ψT t.1 t.2) ≫ G) (G ≫ BaseChangedMatrixComplexHom dZ hdd φR (tZ t) (htZ t)))) ∧
        ∃ E : MatrixComplexCohomology (fun i => (dZ i).map f0.range.subtype) D.β →ₗ[Ql B.p]
            (LevelCochainComplex₃ D (LevelSubgroup D 0 cc) (twistedWeightRep c W ε cc)).homology D.β,
          (∀ z ∈ ⨅ j, unitPart (B := B) (cohomologyMapOfChainMap ((huZ j).map f0.range.subtype) D.β), E z = 0 → z = 0) ∧
          ∀ (w : PlaceOutsideLevel D 0) (j : Fin D.N), ∃ ψ, ArtinGalois.Fam.IsTop D (LevelSubgroup D 0 cc) (twistedWeightRep c W ε cc) w.1 (j.val + 1) ψ ∧
            ∀ z, E (cohomologyMapOfChainMap ((htZ (w, j)).map f0.range.subtype) D.β z) =
              (HomologicalComplex.homologyMap (cochainMapOfHom D ψ) D.β).hom (E z)
def CohomologyEmbeddingOfParts : Prop := NebentypusDataExists → LatticeQuotientFibre → UpNilpotentOnCochains → FiniteCochainModel → TwistedCohomologyEmbedding
end ArtinGalois.Fam
