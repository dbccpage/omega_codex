import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.Operators
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)

section bc
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

abbrev imageRingAlgebra (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) : Algebra c.O (chS f).range :=
  ((chS f).rangeRestrict.comp (algebraMap c.O (LevelWeightDiamondAlgebra D c n))).toAlgebra

def epsA (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (u : FiniteAdelicGL₁₁ D) : ((chS f).range)ˣ :=
  Units.map (chS f).rangeRestrict.toMonoidHom (inverseNebentypusUnit D c n u)

def bcO (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) {R : Type} [CommRing R] [Algebra c.O R] (φR : (chS f).range →+* R)
    (hφ : ∀ o : c.O, φR ((chS f).rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o) :
    @LinearMap c.O c.O _ _ (RingHom.id c.O) (chS f).range R _ _ (@Algebra.toModule _ _ _ _ (imageRingAlgebra f)) _ :=
  letI := imageRingAlgebra f
  { toFun := φR
    map_add' := map_add φR
    map_smul' := fun o a => by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      exact congrArg (· * φR a) (hφ o) }

def coefficientChangeMap₂ (W0 : BasicWeightData D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) {R : Type} [CommRing R] [Algebra c.O R] (φR : (chS f).range →+* R)
    (hφ : ∀ o : c.O, φR ((chS f).rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o) :
    @MaW B D c _ _ (DescendedBasicLattice c W0) (chS f).range _ (imageRingAlgebra f) → MaW D c (DescendedBasicLattice c W0) R :=
  letI := imageRingAlgebra f
  LinearMap.rTensor (DescendedBasicLattice c W0) (bcO f φR hφ)

def IsCoefficientChange (W0 : BasicWeightData D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (cc : ℕ) {R : Type} [CommRing R] [Algebra c.O R]
    (φR : (chS f).range →+* R)
    (hφ : ∀ o : c.O, φR ((chS f).rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o) (ε : FiniteAdelicGL₁₁ D → Rˣ)
    (y' : Fu D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε))
    (y : @Fu B D (chS f).range _ _ _ _ (LevelSubgroup D n cc)
      (@twistedWeightModuleRep B D c _ _ (DescendedBasicLattice c W0) (chS f).range _ (imageRingAlgebra f) n cc (epsA f))) : Prop :=
  ∀ g, y'.1 g = coefficientChangeMap₂ W0 f φR hφ (y.1 g)
end bc


section pieces
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

def IsCochainCoefficientChange (W0 : BasicWeightData D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (cc : ℕ) {R : Type} [CommRing R] [Algebra c.O R]
    (φR : (chS f).range →+* R)
    (hφ : ∀ o : c.O, φR ((chS f).rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o) (ε : FiniteAdelicGL₁₁ D → Rˣ)
    (q : ℕ) (y' : (LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε)).X q)
    (y : (letI := imageRingAlgebra f; LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f))).X q) : Prop :=
  letI := imageRingAlgebra f
  ∀ σ : Fin q → GL (Fin D.N) D.K,
    IsCoefficientChange W0 f cc φR hφ ε ((y' : (Fin q → GL (Fin D.N) D.K) → Fu D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε)) σ)
      ((y : (Fin q → GL (Fin D.N) D.K) → Fu D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f))) σ)

variable (D) in
abbrev FiniteModelOperatorIndex₂ (n : ℕ) : Type := (PlaceOutsideLevel D n × Fin D.N) ⊕ {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} ⊕
  ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 2)) ⊕ ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 1))

def opOf {R : Type} [CommRing R] [Algebra c.O R] {W0 : BasicWeightData D} {cc : ℕ} {ε : FiniteAdelicGL₁₁ D → Rˣ}
    (ψT : PlaceOutsideLevel D n → Fin D.N → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε))
    (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε))
    (ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε)) :
    FiniteModelOperatorIndex₂ D n → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε)
  | Sum.inl (w, j) => ψT w j
  | Sum.inr (Sum.inl w) => ψU w
  | Sum.inr (Sum.inr (Sum.inl (w, i))) => ψP w i.val
  | Sum.inr (Sum.inr (Sum.inr (w, i))) => ψM w i.val
end pieces

set_option maxHeartbeats 800000 in
def NaturalFiniteModelBothMaps : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)),
  D.Neat → D.LevelSupportedAwayFromP → C.Spec2 W0 → ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → χ.Lev n → RamanujanSelberg.IsCuspForm φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f →
    (∀ a : (chS f).range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : (chS f).range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal (chS f).range, (∀ (m : ℕ) (a : (chS f).range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite ((chS f).range ⧸ I m)) →
    (∀ s : ℕ → (chS f).range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    (∀ m, IsOpenLevelIdeal n (aI f I m)) →
    ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
      ∃ c1 : ℕ, ∀ cc, c1 ≤ cc →
      letI := imageRingAlgebra f
      ∃ (rkZ : ℕ → ℕ) (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) (chS f).range)
        (hdd : ∀ i, dZ (i + 1) * dZ i = 0),
        (∃ m0, ∀ i, m0 < i → rkZ i = 0) ∧
        ∃ (aA : BaseChangedMatrixComplex dZ hdd (RingHom.id (chS f).range) ⟶
            LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)))
          (bA : LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) ⟶
            BaseChangedMatrixComplex dZ hdd (RingHom.id (chS f).range)),
          Nonempty (Homotopy (aA ≫ bA) (𝟙 _)) ∧ Nonempty (Homotopy (bA ≫ aA) (𝟙 _)) ∧
          ∀ (R : Type) [CommRing R] [Algebra c.O R] (φR : (chS f).range →+* R)
            (hφ : ∀ o : c.O, φR ((chS f).rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o)
            (ε : FiniteAdelicGL₁₁ D → Rˣ),
            (∀ u, Units.map φR.toMonoidHom (Units.map (chS f).rangeRestrict.toMonoidHom (inverseNebentypusUnit D c n u)) = ε u) →
            ∃ (a : BaseChangedMatrixComplex dZ hdd φR ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε))
              (b : LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) ⟶ BaseChangedMatrixComplex dZ hdd φR),
              Nonempty (Homotopy (a ≫ b) (𝟙 _)) ∧ Nonempty (Homotopy (b ≫ a) (𝟙 _)) ∧
              ∀ (ΨA : LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) ⟶
                  LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)))
                (ΨR : LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) ⟶
                  LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε)),
                (∀ q y' y, IsCochainCoefficientChange W0 f cc φR hφ ε q y' y → IsCochainCoefficientChange W0 f cc φR hφ ε q ((ΨR.f q).hom y') ((ΨA.f q).hom y)) →
                ∀ (q : ℕ) (v : Fin (rkZ q) → (chS f).range),
                  ((a ≫ ΨR ≫ b).f q).hom (fun k => φR (v k)) = fun k => φR (((aA ≫ ΨA ≫ bA).f q).hom v k)

set_option maxHeartbeats 800000 in
def FiniteModelOperatorsBaseChange : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)),
  D.Neat → D.LevelSupportedAwayFromP → C.Spec2 W0 → ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → χ.Lev n → RamanujanSelberg.IsCuspForm φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f →
    (∀ a : (chS f).range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : (chS f).range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal (chS f).range, (∀ (m : ℕ) (a : (chS f).range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite ((chS f).range ⧸ I m)) →
    (∀ s : ℕ → (chS f).range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    (∀ m, IsOpenLevelIdeal n (aI f I m)) →
    ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
      ∃ c2 : ℕ, ∀ cc, c2 ≤ cc →
      letI := imageRingAlgebra f
      (∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}, IsUnit ((Ideal.absNorm w.1.asIdeal : ℕ) : (chS f).range)) ∧
      ∃ opA : FiniteModelOperatorIndex₂ D n → (TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f) ⟶ TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f)),
        (∀ x y, opA x ≫ opA y = opA y ≫ opA x) ∧
        ∀ (R : Type) [CommRing R] [Algebra c.O R] (φR : (chS f).range →+* R)
          (hφ : ∀ o : c.O, φR ((chS f).rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o)
          (ε : FiniteAdelicGL₁₁ D → Rˣ),
          (∀ u, Units.map φR.toMonoidHom (Units.map (chS f).rangeRestrict.toMonoidHom (inverseNebentypusUnit D c n u)) = ε u) →
          ∀ mact : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R,
          (∀ x, mact x = φR ((chS f).rangeRestrict (monoidActionScalar D c n x)) • scAct D (DescendedBasicLattice c W0) R 1 (pPart D x)) →
          ∀ (ψT : PlaceOutsideLevel D n → Fin D.N → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε))
            (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε))
            (ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε)),
          HasOperatorPropertiesOverRing W0 πU cc ε mact ψT ψU ψP ψM →
          ∀ (x : FiniteModelOperatorIndex₂ D n) y' y, IsCoefficientChange W0 f cc φR hφ ε y' y →
            IsCoefficientChange W0 f cc φR hφ ε (ArtinGalois.Fam.Rep.fn D (opOf ψT ψU ψP ψM x) y') (ArtinGalois.Fam.Rep.fn D (opA x) y)

def RingOperatorsOfBaseChange : Prop := NaturalFiniteModelBothMaps → FiniteModelOperatorsBaseChange → FiniteModelOperatorsOverRing

end ArtinGalois.Fam
