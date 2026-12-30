import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.OccurrenceFiniteOrderPoints
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.FiniteModelHecke
import Gln.ArtinConjecture.GaloisFields.Families.ComplexIndependence.ElementHomotopy
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam.UniformLevelHeckeOperators
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

instance algA (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) : Algebra c.O (chS f).range :=
  ((chS f).rangeRestrict.comp ((algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)).comp (algebraMap c.O (WeightIwasawaAlgebra D c)))).toAlgebra

abbrev PPl (D : Datum B) : Type := {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}
abbrev RPl (D : Datum B) (n : ℕ) : Type := {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}
abbrev ConditionOperatorIndex (D : Datum B) (n : ℕ) : Type := PPl D ⊕ ((RPl D n × Fin (B.b + 2)) ⊕ (RPl D n × Fin (B.b + 1)))
abbrev HeckeOperatorIndex₆ (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) : Type := (PlaceOutsideLevel D n × Fin D.N) ⊕ RamifiedHeckeFunction D c W0
abbrev AllOperatorIndex (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) : Type := ConditionOperatorIndex D n ⊕ HeckeOperatorIndex₆ D c W0 n
abbrev InvertibleOperatorIndex₃ (D : Datum B) (n : ℕ) : Type := PPl D ⊕ RPl D n
abbrev NilpotentOperatorIndex₃ (D : Datum B) (n : ℕ) : Type := (RPl D n × Fin (B.b + 2)) ⊕ (RPl D n × Fin (B.b + 1))

section ring
variable (W0 : BasicWeightData D) {R : Type} [CommRing R] [Algebra c.O R] (φ : LevelWeightDiamondAlgebra D c n →+* R) (cc : ℕ)

def invNebentypusInRing (u : FiniteAdelicGL₁₁ D) : Rˣ :=
  Units.map φ.toMonoidHom
    (Units.map (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)).toMonoidHom ((ArtinSoluble.Iwasawa.of (A := c.O)).toHomUnits (normDetCharacter D u)⁻¹) *
      (MonoidHom.toHomUnits (M := LevelWeightDiamondAlgebra D c n) (MonoidAlgebra.of (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n))) (logLowerBlockDet D n u)⁻¹)
abbrev BasicLatticeBaseChange (R : Type) [CommRing R] [Algebra c.O R] : Type := TensorProduct c.O R (DescendedBasicLattice c W0)
def baseChangeTwistedRep : Representation R (LevelSubgroup D n cc) (BasicLatticeBaseChange W0 (c := c) R) :=
  twRep (DescendedBasicLattice c W0) R (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => invNebentypusInRing φ u.1)
def centralElementAction (R : Type) [CommRing R] [Algebra c.O R] (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) :
    BasicLatticeBaseChange W0 (c := c) R →ₗ[R] BasicLatticeBaseChange W0 (c := c) R :=
  if h : (B.p : NumberField.RingOfIntegers D.K) ∈ w.asIdeal then
    scAct D (DescendedBasicLattice c W0) R (lowestWeightEigenvalue (basic D) ⟨w, h⟩ π)⁻¹ (Classical.epsilon (IsUniformiserDiagonalElement ⟨w, h⟩ π)) else 0
def monoidActionOverRing (x : FiniteAdelicGL₁₁ D) : BasicLatticeBaseChange W0 (c := c) R →ₗ[R] BasicLatticeBaseChange W0 (c := c) R :=
  φ (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) ((ArtinSoluble.Iwasawa.of (A := c.O)) (normDetCharacter D x)⁻¹) * LevelWeightDiamondAlgebra.of D c (logUnitPartLeviLowerBlockDet D n x)⁻¹) •
    scAct D (DescendedBasicLattice c W0) R 1 (pPart D x)
abbrev LevelFunctionRep : Rep R (GL (Fin D.N) D.K) := FuR D (LevelSubgroup D n cc) (baseChangeTwistedRep W0 φ cc)
abbrev LevelCochainComplex₂ : CochainComplex (ModuleCat R) ℕ := LevelCochainComplex₃ D (LevelSubgroup D n cc) (baseChangeTwistedRep W0 φ cc)
def IsHeckeElementOperator (hh : RamifiedHeckeFunction D c W0) (ψ : LevelFunctionRep W0 φ cc ⟶ LevelFunctionRep W0 φ cc) : Prop :=
  ∀ Rs : Finset (FiniteAdelicGL₁₁ D), (∀ x ∈ Rs, hh.h x ≠ 0) → (∀ y, hh.h y ≠ 0 → ∃! x, x ∈ Rs ∧ x⁻¹ * y ∈ LocalLevelProductSet D) →
    ∀ F g, (Rep.fn D ψ F).1 g =
      ∑ x ∈ Rs, scAct D (DescendedBasicLattice c W0) R ((hh.h x : c.O) : Ql B.p) (pPart D x) (F.1 (g * x))
def IsIndexedOperatorOverRing (πU : ∀ w : PPl D, w.1.adicCompletion D.K) : AllOperatorIndex D c W0 n → (LevelFunctionRep W0 φ cc ⟶ LevelFunctionRep W0 φ cc) → Prop
  | Sum.inl (Sum.inl w), ψ => IsUpOperator D (LevelSubgroup D n cc) (baseChangeTwistedRep W0 φ cc) w.1 (πU w) (centralElementAction W0 R w.1 (πU w)) ψ
  | Sum.inl (Sum.inr (Sum.inl (w, j))), ψ => IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (baseChangeTwistedRep W0 φ cc) w.1 j.val (monoidActionOverRing W0 φ) ψ
  | Sum.inl (Sum.inr (Sum.inr (w, j))), ψ => IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (baseChangeTwistedRep W0 φ cc) w.1 j.val (monoidActionOverRing W0 φ) ψ
  | Sum.inr (Sum.inl (w, j)), ψ => IsTop D (LevelSubgroup D n cc) (baseChangeTwistedRep W0 φ cc) w.1 (j.val + 1) ψ
  | Sum.inr (Sum.inr hh), ψ => IsHeckeElementOperator W0 φ cc hh ψ

end ring

section comb
variable (W0 : BasicWeightData D) {R : Type} [CommRing R]

def invertibleOperatorSelect : InvertibleOperatorIndex₃ D n → AllOperatorIndex D c W0 n
  | Sum.inl w => Sum.inl (Sum.inl w)
  | Sum.inr w => Sum.inl (Sum.inr (Sum.inl (w, Fin.last (B.b + 1))))
def firstOperatorSelect : NilpotentOperatorIndex₃ D n → AllOperatorIndex D c W0 n
  | Sum.inl x => Sum.inl (Sum.inr (Sum.inl x))
  | Sum.inr x => Sum.inl (Sum.inr (Sum.inr x))
def nCoef (R : Type) [CommRing R] : NilpotentOperatorIndex₃ D n → R
  | Sum.inl (w, j) => (-1 : R) ^ j.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : R)
      (((j.val * (j.val - 1) / 2 : ℕ) : ℤ) - ((j.val * B.b : ℕ) : ℤ))
  | Sum.inr (w, j) => (-1 : R) ^ j.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : R)
      ((j.val * (j.val + 1) / 2 : ℕ) : ℤ)
def nCst (R : Type) [CommRing R] : NilpotentOperatorIndex₃ D n → R
  | Sum.inl (_, j) => (-1 : R) ^ j.val * (Nat.choose (B.b + 1) j.val : R)
  | Sum.inr (_, j) => (Nat.choose B.b j.val : R)
def nComb {M : Type} [AddCommGroup M] [SMul R M] (one : M) (op : AllOperatorIndex D c W0 n → M) : NilpotentOperatorIndex₃ D n → M
  | Sum.inl x => nCoef (n := n) R (Sum.inl x) • op (firstOperatorSelect W0 (Sum.inl x)) - nCst (n := n) R (Sum.inl x) • one
  | Sum.inr x => nCoef (n := n) R (Sum.inr x) • op (firstOperatorSelect W0 (Sum.inr x)) -
      nCst (n := n) R (Sum.inr x) • op (invertibleOperatorSelect W0 (Sum.inr x.1))
end comb

section change
variable (W0 : BasicWeightData D) {R : Type} [CommRing R] [Algebra c.O R] {R' : Type} [CommRing R'] [Algebra c.O R']
  {φ : LevelWeightDiamondAlgebra D c n →+* R} {φ' : LevelWeightDiamondAlgebra D c n →+* R'} {cc : ℕ}

def jR (σ : R →ₐ[c.O] R') : BasicLatticeBaseChange W0 (c := c) R →ₗ[c.O] BasicLatticeBaseChange W0 (c := c) R' := TensorProduct.map σ.toLinearMap LinearMap.id
def InterR (σ : R →ₐ[c.O] R') (ψ : LevelFunctionRep W0 φ cc ⟶ LevelFunctionRep W0 φ cc) (ψ' : LevelFunctionRep W0 φ' cc ⟶ LevelFunctionRep W0 φ' cc) : Prop :=
  ∀ x y, (∀ g, y.1 g = jR W0 σ (x.1 g)) → ∀ g, (Rep.fn D ψ' y).1 g = jR W0 σ ((Rep.fn D ψ x).1 g)
end change

section atF
variable (W0 : BasicWeightData D) {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}

def rangeInclusionAlgHom (hev : ∀ o : c.O, chS f (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (algebraMap c.O (WeightIwasawaAlgebra D c) o)) = (o : Ql B.p)) :
    (chS f).range →ₐ[c.O] Ql B.p where
  toRingHom := (chS f).range.subtype
  commutes' o := hev o

def InterF {cc : ℕ} (hev : ∀ o : c.O, chS f (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (algebraMap c.O (WeightIwasawaAlgebra D c) o)) = (o : Ql B.p))
    (ψ : LevelFunctionRep W0 (chS f).rangeRestrict cc ⟶ LevelFunctionRep W0 (chS f).rangeRestrict cc)
    (ψ' : FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc)) : Prop :=
  ∀ x y, (∀ g, y.1 g = jR W0 (rangeInclusionAlgHom hev) (x.1 g)) →
    ∀ g, (Rep.fn D ψ' y).1 g = jR W0 (rangeInclusionAlgHom hev) ((Rep.fn D ψ x).1 g)

def IsIndexedPadicOperator (cc : ℕ) (πU : ∀ w : PPl D, w.1.adicCompletion D.K) :
    AllOperatorIndex D c W0 n → (FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc)) → Prop
  | Sum.inl (Sum.inl w), ψ => IsUpOperator D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) w.1 (πU w) (zF W0 w.1 (πU w)) ψ
  | Sum.inl (Sum.inr (Sum.inl (w, j))), ψ => IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) w.1 j.val (monoidActionAtPoint W0 f) ψ
  | Sum.inl (Sum.inr (Sum.inr (w, j))), ψ => IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) w.1 j.val (monoidActionAtPoint W0 f) ψ
  | Sum.inr (Sum.inl (w, j)), ψ => IsTop D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) w.1 (j.val + 1) ψ
  | Sum.inr (Sum.inr hh), ψ => IsTwistedHeckeOperator W0 f cc hh ψ
end atF

variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

def PointIdealHypotheses (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (I : ℕ → Ideal (chS f).range) : Prop :=
  IsOfFinOrder χ.μ ∧ (∀ τ, χ.m τ = 0) ∧ χ.Lev n ∧ EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) ∧
    (∀ a : (chS f).range, ‖(a : Ql B.p)‖ ≤ 1) ∧ (∀ a : (chS f).range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) ∧
    (∀ (m : ℕ) (a : (chS f).range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) ∧
    (∀ m, Finite ((chS f).range ⧸ I m)) ∧
    ∀ s : ℕ → (chS f).range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m

abbrev IsIdentityOnCoefficients (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) : Prop :=
  ∀ o : c.O, chS f (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (algebraMap c.O (WeightIwasawaAlgebra D c) o)) = (o : Ql B.p)

abbrev diamondAlgebraReduction (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (I : ℕ → Ideal (chS f).range) (m : ℕ) : LevelWeightDiamondAlgebra D c n →+* (chS f).range ⧸ I m :=
  (Ideal.Quotient.mk (I m)).comp (chS f).rangeRestrict

def baseHom {H : Type} (C : Cx D c H) {R : Type} [CommRing R] (φ : LevelWeightDiamondAlgebra D c n →+* R)
    (t : ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n)) (ht : IsChain (C.d n) t) :
    C.base n φ ⟶ C.base n φ :=
  toCCHom _ _ _ (fun j => (t j).map φ) (fun j => by simp only [← Matrix.map_mul, ht j])

def opC {W0 : BasicWeightData D} (C : Cx D c (RamifiedHeckeFunction D c W0)) {R : Type} [CommRing R] (φ : LevelWeightDiamondAlgebra D c n →+* R) :
    HeckeOperatorIndex₆ D c W0 n → (C.base n φ ⟶ C.base n φ)
  | Sum.inl a => baseHom C φ _ (C.opT_isChain n (T D c n a.1 (a.2.val + 1)))
  | Sum.inr h => baseHom C φ _ (C.opHc n h)

def FinLev : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.Neat → D.LevelSupportedAwayFromP → C.Spec2 W0 →
  ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (I : ℕ → Ideal (chS f).range), PointIdealHypotheses χ f I →
  ∃ πU : ∀ w : PPl D, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) ∧ ∃ c0 : ℕ, ∀ cc, c0 ≤ cc →
    ∀ (m : ℕ) (ψ : AllOperatorIndex D c W0 n → (LevelFunctionRep W0 (diamondAlgebraReduction f I m) cc ⟶ LevelFunctionRep W0 (diamondAlgebraReduction f I m) cc)),
      (∀ x, IsIndexedOperatorOverRing W0 (diamondAlgebraReduction f I m) cc πU x (ψ x)) →
      Matches (C.base n (diamondAlgebraReduction f I m)) (LevelCochainComplex₂ W0 (diamondAlgebraReduction f I m) cc) (InvertibleOperatorIndex₃ D n) (NilpotentOperatorIndex₃ D n)
        (fun j => cochainMapOfHom D (ψ (invertibleOperatorSelect W0 j)))
        (nComb W0 (R := (chS f).range ⧸ I m) (𝟙 (LevelCochainComplex₂ W0 (diamondAlgebraReduction f I m) cc)) fun x => cochainMapOfHom D (ψ x))
        (HeckeOperatorIndex₆ D c W0 n) (opC C (diamondAlgebraReduction f I m)) (fun t => cochainMapOfHom D (ψ (Sum.inr t)))
end ArtinGalois.Fam.UniformLevelHeckeOperators
namespace ArtinGalois.Fam
def FinModelHN : Prop := UniformLevelHeckeOperators.FinLev → FinModelH
end ArtinGalois.Fam
