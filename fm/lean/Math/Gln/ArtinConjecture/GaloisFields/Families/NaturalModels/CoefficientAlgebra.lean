import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.NaturalModel
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeightModuleCoefficientChange
open ArtinGalois.Fam
open DworkFamily.St (Ql)

section defs
variable {B : Base} {D : Datum B} {c : Coef B}

abbrev rangeCoefficientAlgebra (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) : Algebra c.O f0.range :=
  (f0.rangeRestrict.comp (algebraMap c.O (LevelWeightDiamondAlgebra D c 0))).toAlgebra

def bcO (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) {R : Type} [CommRing R] [Algebra c.O R] (φR : f0.range →+* R)
    (hφ : ∀ o : c.O, φR (f0.rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c 0) o)) = algebraMap c.O R o) :
    @LinearMap c.O c.O _ _ (RingHom.id c.O) f0.range R _ _ (@Algebra.toModule _ _ _ _ (rangeCoefficientAlgebra f0)) _ :=
  letI := rangeCoefficientAlgebra f0
  { toFun := φR
    map_add' := map_add φR
    map_smul' := fun o a => by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      exact congrArg (· * φR a) (hφ o) }

def bcW {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) {R : Type} [CommRing R] [Algebra c.O R]
    (φR : f0.range →+* R)
    (hφ : ∀ o : c.O, φR (f0.rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c 0) o)) = algebraMap c.O R o) :
    @MaW B D c _ _ (WeylModuleLattice (CoeffIntegerSubring c) W) f0.range _ (rangeCoefficientAlgebra f0) → MaW D c (WeylModuleLattice (CoeffIntegerSubring c) W) R :=
  letI := rangeCoefficientAlgebra f0
  LinearMap.rTensor (WeylModuleLattice (CoeffIntegerSubring c) W) (bcO f0 φR hφ)

def IsFunctionCoefficientChange {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (εA : FiniteAdelicGL₁₁ D → f0.rangeˣ) (cc : ℕ)
    {R : Type} [CommRing R] [Algebra c.O R] (φR : f0.range →+* R)
    (hφ : ∀ o : c.O, φR (f0.rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c 0) o)) = algebraMap c.O R o)
    (y' : Fu D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc))
    (y : (letI := rangeCoefficientAlgebra f0; Fu D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA f0.range (RingHom.id f0.range) cc))) : Prop :=
  ∀ g, y'.1 g = bcW W f0 φR hφ (y.1 g)

def IsTwistedCochainCoefficientChange {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (εA : FiniteAdelicGL₁₁ D → f0.rangeˣ) (cc : ℕ)
    {R : Type} [CommRing R] [Algebra c.O R] (φR : f0.range →+* R)
    (hφ : ∀ o : c.O, φR (f0.rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c 0) o)) = algebraMap c.O R o) (q : ℕ)
    (y' : (LevelCochainComplex₃ D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc)).X q)
    (y : (letI := rangeCoefficientAlgebra f0; LevelCochainComplex₃ D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA f0.range (RingHom.id f0.range) cc)).X q) : Prop :=
  letI := rangeCoefficientAlgebra f0
  ∀ σ : Fin q → GL (Fin D.N) D.K,
    IsFunctionCoefficientChange W f0 εA cc φR hφ ((y' : (Fin q → GL (Fin D.N) D.K) → Fu D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc)) σ)
      ((y : (Fin q → GL (Fin D.N) D.K) → Fu D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA f0.range (RingHom.id f0.range) cc)) σ)
end defs

set_option maxHeartbeats 800000 in
def TwistedWeightFreeModel : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p), χ.δ = 1 →
    (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) → EvS χ 0 f0 →
    (∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : f0.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal f0.range, (∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite (f0.range ⧸ I m)) →
    (∀ s : ℕ → f0.range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    ∀ (W : LowestWeightDataChoice D (lamOf χ)) (ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ) (εA : FiniteAdelicGL₁₁ D → f0.rangeˣ) (cc : ℕ) (U : Subgroup (FiniteAdelicGL₁₁ D))
      (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))), IsNebentypusData f0 χ W ε εA cc U Uw →
      letI := rangeCoefficientAlgebra f0
      ∃ (rkZ : ℕ → ℕ) (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) f0.range)
        (hdd : ∀ i, dZ (i + 1) * dZ i = 0),
        (∃ m0, ∀ i, m0 < i → rkZ i = 0) ∧
        ∃ (aA : BaseChangedMatrixComplex dZ hdd (RingHom.id f0.range) ⟶
            LevelCochainComplex₃ D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA f0.range (RingHom.id f0.range) cc))
          (bA : LevelCochainComplex₃ D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA f0.range (RingHom.id f0.range) cc) ⟶
            BaseChangedMatrixComplex dZ hdd (RingHom.id f0.range)),
          Nonempty (Homotopy (aA ≫ bA) (𝟙 _)) ∧ Nonempty (Homotopy (bA ≫ aA) (𝟙 _)) ∧
          ∀ (R : Type) [CommRing R] [Algebra c.O R] (φR : f0.range →+* R)
            (hφ : ∀ o : c.O, φR (f0.rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c 0) o)) = algebraMap c.O R o),
            ∃ (a : BaseChangedMatrixComplex dZ hdd φR ⟶ LevelCochainComplex₃ D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc))
              (b : LevelCochainComplex₃ D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc) ⟶ BaseChangedMatrixComplex dZ hdd φR),
              Nonempty (Homotopy (a ≫ b) (𝟙 _)) ∧ Nonempty (Homotopy (b ≫ a) (𝟙 _)) ∧
              ∀ (ΨA : LevelCochainComplex₃ D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA f0.range (RingHom.id f0.range) cc) ⟶
                  LevelCochainComplex₃ D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA f0.range (RingHom.id f0.range) cc))
                (ΨR : LevelCochainComplex₃ D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc) ⟶ LevelCochainComplex₃ D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc)),
                (∀ q y' y, IsTwistedCochainCoefficientChange W f0 εA cc φR hφ q y' y →
                  IsTwistedCochainCoefficientChange W f0 εA cc φR hφ q ((ΨR.f q).hom y') ((ΨA.f q).hom y)) →
                ∀ (q : ℕ) (v : Fin (rkZ q) → f0.range),
                  ((a ≫ ΨR ≫ b).f q).hom (fun k => φR (v k)) = fun k => φR (((aA ≫ ΨA ≫ bA).f q).hom v k)

set_option maxHeartbeats 800000 in
def TwistedWeightHeckeOperators : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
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
      letI := rangeCoefficientAlgebra f0
      ∃ opA : (PlaceOutsideLevel D 0 × Fin D.N) ⊕ {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} →
          (FuR D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA f0.range (RingHom.id f0.range) cc) ⟶
            FuR D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA f0.range (RingHom.id f0.range) cc)),
        (∀ x y, opA x ≫ opA y = opA y ≫ opA x) ∧
        ∀ (R : Type) [CommRing R] [Algebra c.O R] (φR : f0.range →+* R)
          (hφ : ∀ o : c.O, φR (f0.rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c 0) o)) = algebraMap c.O R o)
          ψT ψU, IsHeckeOpsTwistedLattice W εA R φR cc πU ψT ψU →
          (∀ (t : PlaceOutsideLevel D 0 × Fin D.N) y' y, IsFunctionCoefficientChange W f0 εA cc φR hφ y' y →
            IsFunctionCoefficientChange W f0 εA cc φR hφ (ArtinGalois.Fam.Rep.fn D (ψT t.1 t.2) y') (ArtinGalois.Fam.Rep.fn D (opA (Sum.inl t)) y)) ∧
          ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}) y' y, IsFunctionCoefficientChange W f0 εA cc φR hφ y' y →
            IsFunctionCoefficientChange W f0 εA cc φR hφ (ArtinGalois.Fam.Rep.fn D (ψU w) y') (ArtinGalois.Fam.Rep.fn D (opA (Sum.inr w)) y)
end ArtinGaloisProofs.WeightModuleCoefficientChange
