import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.Nilpotence
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)

def FibreMatchLargeLevel : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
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
        ∀ m : ℕ, ∃ c0 : ℕ, ∀ c', c0 ≤ c' → ∀ (R : Type) [CommRing R] [Algebra c.O R] (φR : f0.range →+* R),
          IsQuotientAsCoefficientAlgebra f0 I m φR → ∃ ψT ψU, IsHeckeOpsQuotientModule W0 f0 R φR c' πU ψT ψU ∧
            Matches (BaseChangedMatrixComplex (rangeDifferential C f0) (rangeDifferential_mul_rangeDifferential C f0) φR) (LevelCochainComplex₃ D (LevelSubgroup D 0 c') (MbR W0 f0 R φR c'))
              {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} Empty (fun w => cochainMapOfHom D (ψU w)) (fun e => e.elim) (PlaceOutsideLevel D 0 × Fin D.N)
              (fun t => BaseChangedMatrixComplexHom (rangeDifferential C f0) (rangeDifferential_mul_rangeDifferential C f0) φR (rangeHeckeOperator C f0 t) (isChainMap_rangeHeckeOperator C f0 t)) (fun t => cochainMapOfHom D (ψT t.1 t.2))

def UpNilpotentOfLargeLevelFibre : Prop := FibreMatchLargeLevel → NilFac → LevInclW → FinCcW → UCommW → UpNilpotentOnCochains
end ArtinGalois.Fam
