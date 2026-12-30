import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.NilpotenceLargeLevel
import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.QuotientFibres
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)

def UpNilpotentPositiveLevel : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p), χ.δ = 1 →
    (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) → EvS χ 0 f0 →
    (∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : f0.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal f0.range, (∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite (f0.range ⧸ I m)) →
    (∀ s : ℕ → f0.range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    ∀ (W : LowestWeightDataChoice D (lamOf χ)) (ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ) (εA : FiniteAdelicGL₁₁ D → f0.rangeˣ) (cc : ℕ) (U : Subgroup (FiniteAdelicGL₁₁ D))
      (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))), IsNebentypusData f0 χ W ε εA cc U Uw → 1 ≤ cc →
      (∀ m, CoefficientModuleQuotientIso f0 I W0 W εA cc m) →
      ∃ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) ∧
        UpOperatorsCompatible C f0 I W εA cc πU

def LevInclW1 : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p), χ.δ = 1 →
    (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) → EvS χ 0 f0 →
    (∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : f0.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal f0.range, (∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite (f0.range ⧸ I m)) →
    (∀ s : ℕ → f0.range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    ∀ (W : LowestWeightDataChoice D (lamOf χ)) (ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ) (εA : FiniteAdelicGL₁₁ D → f0.rangeˣ) (cc : ℕ) (U : Subgroup (FiniteAdelicGL₁₁ D))
      (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))), IsNebentypusData f0 χ W ε εA cc U Uw → 1 ≤ cc →
      (∀ m, CoefficientModuleQuotientIso f0 I W0 W εA cc m) →
      ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
      ∀ (m : ℕ) (R : Type) [CommRing R] [Algebra c.O R] (φR : f0.range →+* R), IsQuotientAsCoefficientAlgebra f0 I m φR →
      ∀ c', cc ≤ c' → ∀ ψT ψU, IsHeckeOpsTwistedLattice W εA R φR c' πU ψT ψU → ∀ ψT' ψU', IsHeckeOpsTwistedLattice W εA R φR (c' + 1) πU ψT' ψU' →
        ∃ (ι : LevelCochainComplex₃ D (LevelSubgroup D 0 c') (twistedLatticeRep W εA R φR c') ⟶ LevelCochainComplex₃ D (LevelSubgroup D 0 (c' + 1)) (twistedLatticeRep W εA R φR (c' + 1)))
          (ρ : LevelCochainComplex₃ D (LevelSubgroup D 0 (c' + 1)) (twistedLatticeRep W εA R φR (c' + 1)) ⟶ LevelCochainComplex₃ D (LevelSubgroup D 0 c') (twistedLatticeRep W εA R φR c'))
          (l l' : List {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}),
          ι ≫ ρ = l.foldr (fun w g => cochainMapOfHom D (ψU w) ≫ g) (𝟙 _) ∧
          ρ ≫ ι = l'.foldr (fun w g => cochainMapOfHom D (ψU' w) ≫ g) (𝟙 _) ∧
          (∀ w i, cochainMapOfHom D (ψT w i) ≫ ι = ι ≫ cochainMapOfHom D (ψT' w i) ∧ cochainMapOfHom D (ψT' w i) ≫ ρ = ρ ≫ cochainMapOfHom D (ψT w i)) ∧
          ∀ w, cochainMapOfHom D (ψU w) ≫ ι = ι ≫ cochainMapOfHom D (ψU' w) ∧ cochainMapOfHom D (ψU' w) ≫ ρ = ρ ≫ cochainMapOfHom D (ψU w)

def NebentypusDataPinnedPositiveLevel : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p), χ.δ = 1 →
    (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) → EvS χ 0 f0 →
    (∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : f0.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal f0.range, (∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite (f0.range ⧸ I m)) →
    (∀ s : ℕ → f0.range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    ∃ (W : LowestWeightDataChoice D (lamOf χ)) (ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ) (εA : FiniteAdelicGL₁₁ D → f0.rangeˣ) (cc : ℕ) (U : Subgroup (FiniteAdelicGL₁₁ D))
      (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))), IsNebentypusData f0 χ W ε εA cc U Uw ∧ IsBuiltFromBasicWeight W0 χ W ∧ 1 ≤ cc

def UpNilpotentPositiveLevelOfParts : Prop := FibreMatchLargeLevel → NilFac → LevInclW1 → FinCcW → UCommW → UpNilpotentPositiveLevel
def CohomologyEmbeddingOfPositiveLevel : Prop := NebentypusDataPinnedPositiveLevel → LatticeQuotientFibrePinned → UpNilpotentPositiveLevel → FiniteCochainModel → TwistedCohomologyEmbedding
end ArtinGalois.Fam
