import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.CohomologyEmbedding
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)

section defs
variable {B : Base} {D : Datum B} {c : Coef B}

abbrev MbR (W0 : BasicWeightData D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (R : Type) [CommRing R] [Algebra c.O R] (φR : f0.range →+* R)
    (cc : ℕ) : Representation R (LevelSubgroup D 0 cc) (MaW D c (DescendedBasicLattice c W0) R) :=
  twistedWeightModuleRep D c (DescendedBasicLattice c W0) R 0 cc
    (fun u => Units.map φR.toMonoidHom (Units.map f0.rangeRestrict.toMonoidHom (nebentypusInvUnit D c u)))

def basicDiagonalAction (W0 : BasicWeightData D) (R : Type) [CommRing R] [Algebra c.O R] (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) :
    MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R :=
  if h : (B.p : 𝓞 D.K) ∈ w.asIdeal then
    scAct D (DescendedBasicLattice c W0) R (lowestWeightEigenvalue (basic D) ⟨w, h⟩ π)⁻¹ (Classical.epsilon (IsUniformiserDiagonalElement ⟨w, h⟩ π)) else 0

def IsHeckeOpsQuotientModule (W0 : BasicWeightData D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (R : Type) [CommRing R] [Algebra c.O R] (φR : f0.range →+* R)
    (cc : ℕ) (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K)
    (ψT : PlaceOutsideLevel D 0 → Fin D.N → (FuR D (LevelSubgroup D 0 cc) (MbR W0 f0 R φR cc) ⟶ FuR D (LevelSubgroup D 0 cc) (MbR W0 f0 R φR cc)))
    (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (FuR D (LevelSubgroup D 0 cc) (MbR W0 f0 R φR cc) ⟶ FuR D (LevelSubgroup D 0 cc) (MbR W0 f0 R φR cc))) : Prop :=
  (∀ w i, ArtinGalois.Fam.IsTop D (LevelSubgroup D 0 cc) (MbR W0 f0 R φR cc) w.1 (i.val + 1) (ψT w i)) ∧
    ∀ w, IsUpOperator D (LevelSubgroup D 0 cc) (MbR W0 f0 R φR cc) w.1 (πU w) (basicDiagonalAction W0 R w.1 (πU w)) (ψU w)
end defs

set_option maxHeartbeats 800000 in
def LevelZeroFibreOverQuotient : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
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
        ∃ c0 : ℕ, ∀ c', c0 ≤ c' → ∀ (m : ℕ) (R : Type) [CommRing R] [Algebra c.O R] (φR : f0.range →+* R),
          IsQuotientAsCoefficientAlgebra f0 I m φR → ∃ ψT ψU, IsHeckeOpsQuotientModule W0 f0 R φR c' πU ψT ψU ∧
            Matches (BaseChangedMatrixComplex (rangeDifferential C f0) (rangeDifferential_mul_rangeDifferential C f0) φR) (LevelCochainComplex₃ D (LevelSubgroup D 0 c') (MbR W0 f0 R φR c'))
              {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} Empty (fun w => cochainMapOfHom D (ψU w)) (fun e => e.elim) (PlaceOutsideLevel D 0 × Fin D.N)
              (fun t => BaseChangedMatrixComplexHom (rangeDifferential C f0) (rangeDifferential_mul_rangeDifferential C f0) φR (rangeHeckeOperator C f0 t) (isChainMap_rangeHeckeOperator C f0 t)) (fun t => cochainMapOfHom D (ψT t.1 t.2))

set_option maxHeartbeats 800000 in
def NilFac : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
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
      ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
      ∀ (m : ℕ) (R : Type) [CommRing R] [Algebra c.O R] (φR : f0.range →+* R), IsQuotientAsCoefficientAlgebra f0 I m φR →
        ∃ c1, cc ≤ c1 ∧ ∀ c', c1 ≤ c' →
          ∀ ψT ψU, IsHeckeOpsTwistedLattice W εA R φR c' πU ψT ψU → ∀ ψT' ψU', IsHeckeOpsQuotientModule W0 f0 R φR c' πU ψT' ψU' →
          ∃ (a : LevelCochainComplex₃ D (LevelSubgroup D 0 c') (twistedLatticeRep W εA R φR c') ⟶ LevelCochainComplex₃ D (LevelSubgroup D 0 c') (MbR W0 f0 R φR c'))
            (b : LevelCochainComplex₃ D (LevelSubgroup D 0 c') (MbR W0 f0 R φR c') ⟶ LevelCochainComplex₃ D (LevelSubgroup D 0 c') (twistedLatticeRep W εA R φR c'))
            (l l' : List {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}),
            a ≫ b = l.foldr (fun w g => cochainMapOfHom D (ψU w) ≫ g) (𝟙 _) ∧
            b ≫ a = l'.foldr (fun w g => cochainMapOfHom D (ψU' w) ≫ g) (𝟙 _) ∧
            (∀ w i, cochainMapOfHom D (ψT w i) ≫ a = a ≫ cochainMapOfHom D (ψT' w i) ∧ cochainMapOfHom D (ψT' w i) ≫ b = b ≫ cochainMapOfHom D (ψT w i)) ∧
            ∀ w, cochainMapOfHom D (ψU w) ≫ a = a ≫ cochainMapOfHom D (ψU' w) ∧ cochainMapOfHom D (ψU' w) ≫ b = b ≫ cochainMapOfHom D (ψU w)

set_option maxHeartbeats 800000 in
def LevInclW : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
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

set_option maxHeartbeats 800000 in
def FinCcW : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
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
      ∀ (m : ℕ) (R : Type) [CommRing R] [Algebra c.O R] (φR : f0.range →+* R), IsQuotientAsCoefficientAlgebra f0 I m φR →
      ∀ c', cc ≤ c' → ∀ i, Finite ((LevelCochainComplex₃ D (LevelSubgroup D 0 c') (twistedLatticeRep W εA R φR c')).homology i) ∧
        Finite ((LevelCochainComplex₃ D (LevelSubgroup D 0 c') (MbR W0 f0 R φR c')).homology i)

set_option maxHeartbeats 800000 in
def UCommW : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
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
      ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
      ∀ (m : ℕ) (R : Type) [CommRing R] [Algebra c.O R] (φR : f0.range →+* R), IsQuotientAsCoefficientAlgebra f0 I m φR →
      ∀ c', cc ≤ c' → (∃ ψT ψU, IsHeckeOpsTwistedLattice W εA R φR c' πU ψT ψU) ∧
        (∀ ψT ψU, IsHeckeOpsTwistedLattice W εA R φR c' πU ψT ψU → ∀ w w', ψU w ≫ ψU w' = ψU w' ≫ ψU w) ∧
        ∀ ψT ψU, IsHeckeOpsQuotientModule W0 f0 R φR c' πU ψT ψU → ∀ w w', ψU w ≫ ψU w' = ψU w' ≫ ψU w

def UpNilpotentOfFibre : Prop := LevelZeroFibreOverQuotient → NilFac → LevInclW → FinCcW → UCommW → UpNilpotentOnCochains

end ArtinGalois.Fam
