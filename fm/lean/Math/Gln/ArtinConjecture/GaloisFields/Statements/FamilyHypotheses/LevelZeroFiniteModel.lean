import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.LevelZeroComparison
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
section f0defs
variable {B : Base} {D : Datum B} {c : Coef B} (W0 : BasicWeightData D) {n : ℕ} (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) (cc : ℕ)

def invNebentypusAtWeightPoint (u : FiniteAdelicGL₁₁ D) : (Ql B.p)ˣ :=
  Units.map f.toMonoidHom
    (Units.map (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)).toMonoidHom ((ArtinSoluble.Iwasawa.of (A := c.O)).toHomUnits (normDetCharacter D u)⁻¹) *
      (MonoidHom.toHomUnits (M := LevelWeightDiamondAlgebra D c n) (MonoidAlgebra.of (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n))) (logLowerBlockDet D n u)⁻¹)
def twistedLevelRepAtPoint : Representation (Ql B.p) (LevelSubgroup D n cc) (LatticeScalarExtension W0 (c := c)) :=
  twRep (DescendedBasicLattice c W0) (Ql B.p) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => invNebentypusAtWeightPoint f u.1)
def monoidActionAtWeightPoint (x : FiniteAdelicGL₁₁ D) : LatticeScalarExtension W0 (c := c) →ₗ[Ql B.p] LatticeScalarExtension W0 (c := c) :=
  f (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) ((ArtinSoluble.Iwasawa.of (A := c.O)) (normDetCharacter D x)⁻¹) * LevelWeightDiamondAlgebra.of D c (logUnitPartLeviLowerBlockDet D n x)⁻¹) •
    scAct D (DescendedBasicLattice c W0) (Ql B.p) 1 (pPart D x)
abbrev TwistedCohomologyAtPoint (i : ℕ) : Type := (LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc)).homology i
structure OperatorChoiceAtLevel (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K) where
  T : PlaceOutsideLevel D n → Fin D.N → (FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc))
  U : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc))
  P : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc))
  M : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc))
  hT : ∀ w i, IsTop D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc) w.1 (i.val + 1) (T w i)
  hU : ∀ w, IsUpOperator D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc) w.1 (πU w) (zF W0 w.1 (πU w)) (U w)
  hP : ∀ w i, i ≤ B.b + 1 → IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc) w.1 i (monoidActionAtWeightPoint W0 f) (P w i)
  hM : ∀ w i, i ≤ B.b → IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc) w.1 i (monoidActionAtWeightPoint W0 f) (M w i)

variable {W0 f cc}
abbrev twistedCohomologyEnd (i : ℕ) (m : LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc)) :
    Module.End (Ql B.p) (TwistedCohomologyAtPoint W0 f cc i) := (HomologicalComplex.homologyMap m i).hom
variable {πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K}
def InvertibleOperatorFamilyAtLevel (o : OperatorChoiceAtLevel W0 f cc πU) (i : ℕ) : InvertibleOperatorIndex D n → Module.End (Ql B.p) (TwistedCohomologyAtPoint W0 f cc i)
  | Sum.inl w => twistedCohomologyEnd i (cochainMapOfHom D (o.U w))
  | Sum.inr w => twistedCohomologyEnd i (cochainMapOfHom D (o.P w (B.b + 1)))
def TopNilpotentOperatorFamily (o : OperatorChoiceAtLevel W0 f cc πU) (i : ℕ) : NilpotentOperatorIndex D n → Module.End (Ql B.p) (TwistedCohomologyAtPoint W0 f cc i)
  | Sum.inl (w, j) => ((-1 : Ql B.p) ^ j.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : Ql B.p)
          (((j.val * (j.val - 1) / 2 : ℕ) : ℤ) - ((j.val * B.b : ℕ) : ℤ))) • twistedCohomologyEnd i (cochainMapOfHom D (o.P w j.val)) -
        ((-1 : Ql B.p) ^ j.val * (Nat.choose (B.b + 1) j.val : Ql B.p)) • 1
  | Sum.inr (w, j) => ((-1 : Ql B.p) ^ j.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : Ql B.p)
          ((j.val * (j.val + 1) / 2 : ℕ) : ℤ)) • twistedCohomologyEnd i (cochainMapOfHom D (o.M w j.val)) -
        (Nat.choose B.b j.val : Ql B.p) • twistedCohomologyEnd i (cochainMapOfHom D (o.P w (B.b + 1)))
end f0defs
set_option maxHeartbeats 800000 in
def NaturalFiniteModelLevelZero : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p), χ.δ = 1 →
    (IsOfFinOrder χ.μ ∨ (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep)) → EvS χ 0 f0 →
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
def LevelZeroComparison : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p), χ.δ = 1 →
    (IsOfFinOrder χ.μ ∨ (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep)) → EvS χ 0 f0 →
    (∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : f0.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal f0.range, (∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite (f0.range ⧸ I m)) →
    (∀ s : ℕ → f0.range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
    ∀ c0 : ℕ, ∃ cc, c0 ≤ cc ∧ ∃ o : OperatorChoiceAtLevel W0 f0 cc πU,
    ∃ (wt : (D.K →+* ℂ) → Fin D.N → ℤ) (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (σ : Representation ℂ (GL (Fin D.N) D.K) V) (Vp : Type) (_ : AddCommGroup Vp) (_ : Module (Ql B.p) Vp)
      (ρ : Representation (Ql B.p) (GL (Fin D.N) D.K) Vp) (e : Vp →ₛₗ[(B.iC : Ql B.p →+* ℂ)] V) (U : Subgroup (FiniteAdelicGL₁₁ D))
      (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))),
      ArtinGalois.RCt.IsWt wt σ ∧ Function.Bijective e ∧ (∀ γ v, e (ρ γ v) = σ γ (e v)) ∧ ArtinGalois.CuspidalCohomologyInputs.Lev D U Uw {w | D.LiesAbovePlaceSet₂ D.S0 w} ∧
      ∃ g : TwistedCohomologyAtPoint W0 f0 cc D.β →ₗ[Ql B.p] HcV D U ρ D.β,
        (∀ x ∈ (⨅ j, unitPart (B := B) (InvertibleOperatorFamilyAtLevel o D.β j)) ⊓ ⨅ k, nilPart (B := B) (TopNilpotentOperatorFamily o D.β k), g x = 0 → x = 0) ∧
        ∀ (w : PlaceOutsideLevel D 0) (j : Fin D.N) (ϖ : (w.1.adicCompletion D.K)ˣ), RamanujanSelberg.Unif w.1 ϖ →
          ∀ t, ArtinGalois.CohomologicalHeckeSystems.IsLoc D w.1 (j.val + 1) ϖ t → ∀ φp, IsDoubleCosetHeckeOperator D U ρ t φp →
            ∀ x, g (twistedCohomologyEnd D.β (cochainMapOfHom D (o.T w j)) x) = EndHRc D U ρ φp D.β (g x)

def FinModel0cN : Prop := NaturalFiniteModelLevelZero → LevelZeroComparison → FinModel0c
end ArtinGalois.Fam
