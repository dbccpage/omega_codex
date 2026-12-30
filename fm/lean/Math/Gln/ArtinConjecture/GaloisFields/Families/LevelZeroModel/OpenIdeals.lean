import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.NaturalFiniteModelCases
import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.Shapiro
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteModelCoefficientChange
open ArtinGalois.Fam
open DworkFamily.St (Ql)
section gdefs
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}
abbrev aG (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) (I : ℕ → Ideal f.range) (m : ℕ) : Ideal (LevelWeightDiamondAlgebra D c n) :=
  (I m).comap f.rangeRestrict

def levelQuotientEquiv₂ (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) (I : ℕ → Ideal f.range) (m : ℕ) :
    LevelWeightDiamondAlgebra D c n ⧸ aG f I m ≃+* f.range ⧸ I m :=
  RingEquiv.ofBijective (Ideal.quotientMap (I m) f.rangeRestrict le_rfl)
    ⟨Ideal.quotientMap_injective, Ideal.quotientMap_surjective (RingHom.rangeRestrict_surjective _)⟩

def rangeToQuotientHom (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) (I : ℕ → Ideal f.range) (m : ℕ) : f.range →+* LevelWeightDiamondAlgebra D c n ⧸ aG f I m :=
  (levelQuotientEquiv₂ f I m).symm.toRingHom.comp (Ideal.Quotient.mk (I m))

abbrev algG (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) : Algebra c.O f.range :=
  (f.rangeRestrict.comp (algebraMap c.O (LevelWeightDiamondAlgebra D c n))).toAlgebra

def nebentypusUnitOverRange (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) (u : FiniteAdelicGL₁₁ D) : (f.range)ˣ :=
  Units.map f.rangeRestrict.toMonoidHom (inverseNebentypusUnit D c n u)

def coeffRingLinearMap (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) {R : Type} [CommRing R] [Algebra c.O R] (φR : f.range →+* R)
    (hφ : ∀ o : c.O, φR (f.rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o) :
    @LinearMap c.O c.O _ _ (RingHom.id c.O) f.range R _ _ (@Algebra.toModule _ _ _ _ (algG f)) _ :=
  letI := algG f
  { toFun := φR
    map_add' := map_add φR
    map_smul' := fun o a => by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      exact congrArg (· * φR a) (hφ o) }

def coeffChangeModule (W0 : BasicWeightData D) (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) {R : Type} [CommRing R] [Algebra c.O R] (φR : f.range →+* R)
    (hφ : ∀ o : c.O, φR (f.rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o) :
    @MaW B D c _ _ (DescendedBasicLattice c W0) f.range _ (algG f) → MaW D c (DescendedBasicLattice c W0) R :=
  letI := algG f
  LinearMap.rTensor (DescendedBasicLattice c W0) (coeffRingLinearMap f φR hφ)

def IsCoefficientChangeOf (W0 : BasicWeightData D) (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) (cc : ℕ) {R : Type} [CommRing R] [Algebra c.O R]
    (φR : f.range →+* R)
    (hφ : ∀ o : c.O, φR (f.rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o) (ε : FiniteAdelicGL₁₁ D → Rˣ)
    (y' : Fu D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε))
    (y : @Fu B D f.range _ _ _ _ (LevelSubgroup D n cc)
      (@twistedWeightModuleRep B D c _ _ (DescendedBasicLattice c W0) f.range _ (algG f) n cc (nebentypusUnitOverRange f))) : Prop :=
  ∀ g, y'.1 g = coeffChangeModule W0 f φR hφ (y.1 g)
def IsCochainCoeffChange (W0 : BasicWeightData D) (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) (cc : ℕ) {R : Type} [CommRing R] [Algebra c.O R]
    (φR : f.range →+* R)
    (hφ : ∀ o : c.O, φR (f.rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o) (ε : FiniteAdelicGL₁₁ D → Rˣ)
    (q : ℕ) (y' : (LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε)).X q)
    (y : (letI := algG f; LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) f.range n cc (nebentypusUnitOverRange f))).X q) : Prop :=
  letI := algG f
  ∀ σ : Fin q → GL (Fin D.N) D.K,
    IsCoefficientChangeOf W0 f cc φR hφ ε ((y' : (Fin q → GL (Fin D.N) D.K) → Fu D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε)) σ)
      ((y : (Fin q → GL (Fin D.N) D.K) → Fu D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) f.range n cc (nebentypusUnitOverRange f))) σ)

end gdefs

set_option maxHeartbeats 800000 in
def NaturalLevelCoefficients {B : Base} {D : Datum B} {c : Coef B} (W0 : BasicWeightData D) (n : ℕ) (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) : Prop :=
    IsLocalRing f.range ∧
    ∃ c1 : ℕ, ∀ cc, c1 ≤ cc →
      1 ≤ cc ∧ HasTorsionFreeLocalFactor (LevelSubgroup D n cc) ∧
      letI := algG f
      ∃ (r : ℕ) (g : Fin r → FiniteAdelicGL₁₁ D) (d : ℕ),
        (∀ x : FiniteAdelicGL₁₁ D, ∃ i γ, ∃ u ∈ LevelSubgroup D n cc, x = iK D γ * g i * u) ∧
        (∀ i j γ, ∀ u ∈ LevelSubgroup D n cc, g j = iK D γ * g i * u → i = j) ∧
        ∃ (ρA : ∀ i, arithmeticStabiliser D (LevelSubgroup D n cc) (g i) →* Matrix (Fin d) (Fin d) f.range)
          (eA : MaW D c (DescendedBasicLattice c W0) f.range ≃ₗ[f.range] (Fin d → f.range)),
          (∀ i γ x, eA (stabRep D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) f.range n cc (nebentypusUnitOverRange f)) (g i) γ x) =
            matRep (ρA i) (RingHom.id f.range) γ (eA x)) ∧
          ∀ (R : Type) [CommRing R] [Algebra c.O R] (φR : f.range →+* R)
            (hφ : ∀ o : c.O, φR (f.rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o)
            (ε : FiniteAdelicGL₁₁ D → Rˣ),
            (∀ u, Units.map φR.toMonoidHom (Units.map f.rangeRestrict.toMonoidHom (inverseNebentypusUnit D c n u)) = ε u) →
            (∀ (s : f.range) x, coeffChangeModule W0 f φR hφ (s • x) = φR s • coeffChangeModule W0 f φR hφ x) ∧
            (∀ u x, coeffChangeModule W0 f φR hφ (twistedWeightModuleRep D c (DescendedBasicLattice c W0) f.range n cc (nebentypusUnitOverRange f) u x) =
              twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε u (coeffChangeModule W0 f φR hφ x)) ∧
            ∃ e : MaW D c (DescendedBasicLattice c W0) R ≃ₗ[R] (Fin d → R),
              (∀ i γ x, e (stabRep D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) (g i) γ x) =
                matRep (ρA i) φR γ (e x)) ∧
              ∀ x, e (coeffChangeModule W0 f φR hφ x) = fun k => φR (eA x k)

set_option maxHeartbeats 800000 in
def NaturalModelEquivalence {B : Base} {D : Datum B} {c : Coef B} (W0 : BasicWeightData D) (n : ℕ) (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) : Prop :=
    ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
      ∃ c1 : ℕ, ∀ cc, c1 ≤ cc →
      letI := algG f
      ∃ (rkZ : ℕ → ℕ) (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) f.range)
        (hdd : ∀ i, dZ (i + 1) * dZ i = 0),
        (∃ m0, ∀ i, m0 < i → rkZ i = 0) ∧
        ∃ (aA : BaseChangedMatrixComplex dZ hdd (RingHom.id f.range) ⟶
            LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) f.range n cc (nebentypusUnitOverRange f)))
          (bA : LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) f.range n cc (nebentypusUnitOverRange f)) ⟶
            BaseChangedMatrixComplex dZ hdd (RingHom.id f.range)),
          Nonempty (Homotopy (aA ≫ bA) (𝟙 _)) ∧ Nonempty (Homotopy (bA ≫ aA) (𝟙 _)) ∧
          ∀ (R : Type) [CommRing R] [Algebra c.O R] (φR : f.range →+* R)
            (hφ : ∀ o : c.O, φR (f.rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o)
            (ε : FiniteAdelicGL₁₁ D → Rˣ),
            (∀ u, Units.map φR.toMonoidHom (Units.map f.rangeRestrict.toMonoidHom (inverseNebentypusUnit D c n u)) = ε u) →
            ∃ (a : BaseChangedMatrixComplex dZ hdd φR ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε))
              (b : LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) ⟶ BaseChangedMatrixComplex dZ hdd φR),
              Nonempty (Homotopy (a ≫ b) (𝟙 _)) ∧ Nonempty (Homotopy (b ≫ a) (𝟙 _)) ∧
              ∀ (ΨA : LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) f.range n cc (nebentypusUnitOverRange f)) ⟶
                  LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) f.range n cc (nebentypusUnitOverRange f)))
                (ΨR : LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) ⟶
                  LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε)),
                (∀ q y' y, IsCochainCoeffChange W0 f cc φR hφ ε q y' y → IsCochainCoeffChange W0 f cc φR hφ ε q ((ΨR.f q).hom y') ((ΨA.f q).hom y)) →
                ∀ (q : ℕ) (v : Fin (rkZ q) → f.range),
                  ((a ≫ ΨR ≫ b).f q).hom (fun k => φR (v k)) = fun k => φR (((aA ≫ ΨA ≫ bA).f q).hom v k)

set_option maxHeartbeats 800000 in
def LevelZeroOperatorProperty {B : Base} {D : Datum B} {c : Coef B} (W0 : BasicWeightData D) (n : ℕ) (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) : Prop :=
    ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
      ∃ c2 : ℕ, ∀ cc, c2 ≤ cc →
      letI := algG f
      (∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}, IsUnit ((Ideal.absNorm w.1.asIdeal : ℕ) : f.range)) ∧
      ∃ opA : FiniteModelOperatorIndex₂ D n → (TwistedWeightCochains (R := f.range) c W0 n cc (nebentypusUnitOverRange f) ⟶ TwistedWeightCochains (R := f.range) c W0 n cc (nebentypusUnitOverRange f)),
        (∀ x y, opA x ≫ opA y = opA y ≫ opA x) ∧
        ∀ (R : Type) [CommRing R] [Algebra c.O R] (φR : f.range →+* R)
          (hφ : ∀ o : c.O, φR (f.rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o)
          (ε : FiniteAdelicGL₁₁ D → Rˣ),
          (∀ u, Units.map φR.toMonoidHom (Units.map f.rangeRestrict.toMonoidHom (inverseNebentypusUnit D c n u)) = ε u) →
          ∀ mact : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R,
          (∀ x, mact x = φR (f.rangeRestrict (monoidActionScalar D c n x)) • scAct D (DescendedBasicLattice c W0) R 1 (pPart D x)) →
          ∀ (ψT : PlaceOutsideLevel D n → Fin D.N → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε))
            (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε))
            (ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε)),
          HasOperatorPropertiesOverRing W0 πU cc ε mact ψT ψU ψP ψM →
          ∀ (x : FiniteModelOperatorIndex₂ D n) y' y, IsCoefficientChangeOf W0 f cc φR hφ ε y' y →
            IsCoefficientChangeOf W0 f cc φR hφ ε (ArtinGalois.Fam.Rep.fn D (opOf ψT ψU ψP ψM x) y') (ArtinGalois.Fam.Rep.fn D (opA x) y)

set_option maxHeartbeats 800000 in
def OperatorsOverQuotient {B : Base} {D : Datum B} {c : Coef B} (W0 : BasicWeightData D) (n : ℕ) (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) : Prop :=
    ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
      ∃ c1 : ℕ, ∀ cc, c1 ≤ cc →
      ∃ (rkZ : ℕ → ℕ)
        (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) f.range)
        (hdd : ∀ i, dZ (i + 1) * dZ i = 0)
        (uZ : InvertibleOperatorIndex D n → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) f.range)
        (nZ : NilpotentOperatorIndex D n → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) f.range)
        (tZ : PlaceOutsideLevel D n × Fin D.N → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) f.range)
        (huZ : ∀ j, IsCM dZ dZ (uZ j)) (hnZ : ∀ k, IsCM dZ dZ (nZ k)) (htZ : ∀ t, IsCM dZ dZ (tZ t)),
        (∃ m0, ∀ i, m0 < i → rkZ i = 0) ∧
        (∀ x y : (InvertibleOperatorIndex D n ⊕ NilpotentOperatorIndex D n) ⊕ (PlaceOutsideLevel D n × Fin D.N),
          ChainHomotopic dZ (fun i => Sum.elim (Sum.elim uZ nZ) tZ x i * Sum.elim (Sum.elim uZ nZ) tZ y i)
            (fun i => Sum.elim (Sum.elim uZ nZ) tZ y i * Sum.elim (Sum.elim uZ nZ) tZ x i)) ∧
        (∀ (R : Type) [CommRing R] [Algebra c.O R] (φR : f.range →+* R),
          (∀ o : c.O, φR (f.rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o) →
          ∀ ε : FiniteAdelicGL₁₁ D → Rˣ, (∀ u, Units.map φR.toMonoidHom (Units.map f.rangeRestrict.toMonoidHom (inverseNebentypusUnit D c n u)) = ε u) →
          ∀ mact : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R,
          (∀ x, mact x = φR (f.rangeRestrict (monoidActionScalar D c n x)) • scAct D (DescendedBasicLattice c W0) R 1 (pPart D x)) →
          ∀ (ψT : PlaceOutsideLevel D n → Fin D.N → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε))
            (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε))
            (ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε)),
          HasOperatorPropertiesOverRing W0 πU cc ε mact ψT ψU ψP ψM →
          ∃ G : LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) ⟶ BaseChangedMatrixComplex dZ hdd φR,
            (∀ i, Function.Bijective (HomologicalComplex.homologyMap G i).hom) ∧
            (∀ j i, HomologicalComplex.homologyMap (UOperatorOverRing ψU ψP j ≫ G) i =
              HomologicalComplex.homologyMap (G ≫ BaseChangedMatrixComplexHom dZ hdd φR (uZ j) (huZ j)) i) ∧
            (∀ k i, HomologicalComplex.homologyMap (NOperatorOverRing ψP ψM k ≫ G) i =
              HomologicalComplex.homologyMap (G ≫ BaseChangedMatrixComplexHom dZ hdd φR (nZ k) (hnZ k)) i) ∧
            ∀ t, Nonempty (Homotopy (cochainMapOfHom D (ψT t.1 t.2) ≫ G) (G ≫ BaseChangedMatrixComplexHom dZ hdd φR (tZ t) (htZ t))))

set_option maxHeartbeats 800000 in
def OperatorsOverRange {B : Base} {D : Datum B} {c : Coef B} (W0 : BasicWeightData D) (n : ℕ) (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) : Prop :=
    ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
      ∃ c1 : ℕ, ∀ cc, c1 ≤ cc → ∀ (o : OperatorChoiceAtLevel W0 f cc πU),
      ∃ (rkZ : ℕ → ℕ)
        (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) f.range)
        (hdd : ∀ i, dZ (i + 1) * dZ i = 0)
        (uZ : InvertibleOperatorIndex D n → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) f.range)
        (nZ : NilpotentOperatorIndex D n → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) f.range)
        (tZ : PlaceOutsideLevel D n × Fin D.N → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) f.range)
        (huZ : ∀ j, IsCM dZ dZ (uZ j)) (hnZ : ∀ k, IsCM dZ dZ (nZ k)) (htZ : ∀ t, IsCM dZ dZ (tZ t)),
        (∃ m0, ∀ i, m0 < i → rkZ i = 0) ∧
        (∀ x y : (InvertibleOperatorIndex D n ⊕ NilpotentOperatorIndex D n) ⊕ (PlaceOutsideLevel D n × Fin D.N),
          ChainHomotopic dZ (fun i => Sum.elim (Sum.elim uZ nZ) tZ x i * Sum.elim (Sum.elim uZ nZ) tZ y i)
            (fun i => Sum.elim (Sum.elim uZ nZ) tZ y i * Sum.elim (Sum.elim uZ nZ) tZ x i)) ∧
        (∀ (R : Type) [CommRing R] [Algebra c.O R] (φR : f.range →+* R),
          (∀ o : c.O, φR (f.rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o) →
          ∀ ε : FiniteAdelicGL₁₁ D → Rˣ, (∀ u, Units.map φR.toMonoidHom (Units.map f.rangeRestrict.toMonoidHom (inverseNebentypusUnit D c n u)) = ε u) →
          ∀ mact : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R,
          (∀ x, mact x = φR (f.rangeRestrict (monoidActionScalar D c n x)) • scAct D (DescendedBasicLattice c W0) R 1 (pPart D x)) →
          ∀ (ψT : PlaceOutsideLevel D n → Fin D.N → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε))
            (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε))
            (ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε)),
          HasOperatorPropertiesOverRing W0 πU cc ε mact ψT ψU ψP ψM →
          ∃ G : LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) ⟶ BaseChangedMatrixComplex dZ hdd φR,
            (∀ i, Function.Bijective (HomologicalComplex.homologyMap G i).hom) ∧
            (∀ j i, HomologicalComplex.homologyMap (UOperatorOverRing ψU ψP j ≫ G) i =
              HomologicalComplex.homologyMap (G ≫ BaseChangedMatrixComplexHom dZ hdd φR (uZ j) (huZ j)) i) ∧
            (∀ k i, HomologicalComplex.homologyMap (NOperatorOverRing ψP ψM k ≫ G) i =
              HomologicalComplex.homologyMap (G ≫ BaseChangedMatrixComplexHom dZ hdd φR (nZ k) (hnZ k)) i) ∧
            ∀ t, Nonempty (Homotopy (cochainMapOfHom D (ψT t.1 t.2) ≫ G) (G ≫ BaseChangedMatrixComplexHom dZ hdd φR (tZ t) (htZ t)))) ∧
        ∃ e : ∀ i, MatrixComplexCohomology (fun i => (dZ i).map f.range.subtype) i ≃ₗ[Ql B.p] TwistedCohomologyAtPoint W0 f cc i,
          ∀ i, (∀ (j : InvertibleOperatorIndex D n) (z : MatrixComplexCohomology (fun i => (dZ i).map f.range.subtype) i),
              e i (cohomologyMapOfChainMap ((huZ j).map f.range.subtype) i z) = InvertibleOperatorFamilyAtLevel o i j (e i z)) ∧
            (∀ (k : NilpotentOperatorIndex D n) (z : MatrixComplexCohomology (fun i => (dZ i).map f.range.subtype) i),
              e i (cohomologyMapOfChainMap ((hnZ k).map f.range.subtype) i z) = TopNilpotentOperatorFamily o i k (e i z)) ∧
            ∀ (w : PlaceOutsideLevel D n) (j : Fin D.N) (z : MatrixComplexCohomology (fun i => (dZ i).map f.range.subtype) i),
              e i (cohomologyMapOfChainMap ((htZ (w, j)).map f.range.subtype) i z) = twistedCohomologyEnd i (cochainMapOfHom D (o.T w j)) (e i z)

set_option maxHeartbeats 800000 in
def ModG {B : Base} {D : Datum B} {c : Coef B} (W0 : BasicWeightData D) (n : ℕ) (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) (I : ℕ → Ideal f.range) : Prop :=
    ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
      ∃ c1 : ℕ, ∀ cc, c1 ≤ cc → ∀ (o : OperatorChoiceAtLevel W0 f cc πU),
      ∃ (rkZ : ℕ → ℕ)
        (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) f.range)
        (hdd : ∀ i, dZ (i + 1) * dZ i = 0)
        (uZ : InvertibleOperatorIndex D n → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) f.range)
        (nZ : NilpotentOperatorIndex D n → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) f.range)
        (tZ : PlaceOutsideLevel D n × Fin D.N → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) f.range)
        (huZ : ∀ j, IsCM dZ dZ (uZ j)) (hnZ : ∀ k, IsCM dZ dZ (nZ k)) (htZ : ∀ t, IsCM dZ dZ (tZ t)),
        (∃ m0, ∀ i, m0 < i → rkZ i = 0) ∧
        (∀ x y : (InvertibleOperatorIndex D n ⊕ NilpotentOperatorIndex D n) ⊕ (PlaceOutsideLevel D n × Fin D.N),
          ChainHomotopic dZ (fun i => Sum.elim (Sum.elim uZ nZ) tZ x i * Sum.elim (Sum.elim uZ nZ) tZ y i)
            (fun i => Sum.elim (Sum.elim uZ nZ) tZ y i * Sum.elim (Sum.elim uZ nZ) tZ x i)) ∧
        (∀ m (ψT : PlaceOutsideLevel D n → Fin D.N → (CoefficientModuleCochains W0 n (aG f I m) cc ⟶ CoefficientModuleCochains W0 n (aG f I m) cc))
          (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (CoefficientModuleCochains W0 n (aG f I m) cc ⟶ CoefficientModuleCochains W0 n (aG f I m) cc))
          (ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (CoefficientModuleCochains W0 n (aG f I m) cc ⟶ CoefficientModuleCochains W0 n (aG f I m) cc)),
          HasOperatorPropertiesAt W0 πU (aG f I m) cc ψT ψU ψP ψM →
          ∃ G : LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aG f I m) cc) ⟶ BaseChangedMatrixComplex dZ hdd (rangeToQuotientHom f I m),
            (∀ i, Function.Bijective (HomologicalComplex.homologyMap G i).hom) ∧
            (∀ j i, HomologicalComplex.homologyMap (InvertibleOperatorFamily ψU ψP j ≫ G) i =
              HomologicalComplex.homologyMap (G ≫ BaseChangedMatrixComplexHom dZ hdd (rangeToQuotientHom f I m) (uZ j) (huZ j)) i) ∧
            (∀ k i, HomologicalComplex.homologyMap (NilpotentOperatorFamily ψP ψM k ≫ G) i =
              HomologicalComplex.homologyMap (G ≫ BaseChangedMatrixComplexHom dZ hdd (rangeToQuotientHom f I m) (nZ k) (hnZ k)) i) ∧
            ∀ t, Nonempty (Homotopy (cochainMapOfHom D (ψT t.1 t.2) ≫ G) (G ≫ BaseChangedMatrixComplexHom dZ hdd (rangeToQuotientHom f I m) (tZ t) (htZ t)))) ∧
        ∃ e : ∀ i, MatrixComplexCohomology (fun i => (dZ i).map f.range.subtype) i ≃ₗ[Ql B.p] TwistedCohomologyAtPoint W0 f cc i,
          ∀ i, (∀ (j : InvertibleOperatorIndex D n) (z : MatrixComplexCohomology (fun i => (dZ i).map f.range.subtype) i),
              e i (cohomologyMapOfChainMap ((huZ j).map f.range.subtype) i z) = InvertibleOperatorFamilyAtLevel o i j (e i z)) ∧
            (∀ (k : NilpotentOperatorIndex D n) (z : MatrixComplexCohomology (fun i => (dZ i).map f.range.subtype) i),
              e i (cohomologyMapOfChainMap ((hnZ k).map f.range.subtype) i z) = TopNilpotentOperatorFamily o i k (e i z)) ∧
            ∀ (w : PlaceOutsideLevel D n) (j : Fin D.N) (z : MatrixComplexCohomology (fun i => (dZ i).map f.range.subtype) i),
              e i (cohomologyMapOfChainMap ((htZ (w, j)).map f.range.subtype) i z) = twistedCohomologyEnd i (cochainMapOfHom D (o.T w j)) (e i z)

end ArtinGaloisProofs.FiniteModelCoefficientChange
