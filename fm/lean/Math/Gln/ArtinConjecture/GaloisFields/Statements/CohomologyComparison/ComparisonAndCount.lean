import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.FiniteLevelAndLimit
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.Commutation
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
abbrev chS {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {L : Type} [Field L] (f : AbstractLevelHeckeAlgebra D c n →+* L) : LevelWeightDiamondAlgebra D c n →+* L :=
  f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))
def GalStabIn : Prop := ∀ (B : Base) (D : Datum B) (n cc : ℕ) (γ : DworkFamily.St.AbsGaloisRat) (hγ : GalK D γ), 1 ≤ cc →
  ∀ u ∈ LevelSubgroup D n cc, ∀ a : IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers D.K) D.K ≃+*
      IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers D.K) D.K,
    (∀ x : D.K, a (algebraMap D.K _ x) = algebraMap D.K _ (gRes D γ hγ x)) → gA D a γ u ∈ LevelSubgroup D n cc
section f53in
variable {B : Base} {D : Datum B} {c : Coef B} (W0 : BasicWeightData D) {n : ℕ} (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (cc : ℕ)

def invNebentypusAtPoint (u : FiniteAdelicGL₁₁ D) : (Ql B.p)ˣ :=
  Units.map (chS f).toMonoidHom
    (Units.map (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)).toMonoidHom ((ArtinSoluble.Iwasawa.of (A := c.O)).toHomUnits (normDetCharacter D u)⁻¹) *
      (MonoidHom.toHomUnits (M := LevelWeightDiamondAlgebra D c n) (MonoidAlgebra.of (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n))) (logLowerBlockDet D n u)⁻¹)
abbrev LatticeScalarExtension : Type := TensorProduct c.O (Ql B.p) (DescendedBasicLattice c W0)
def twistedLevelRepAtPoint₂ : Representation (Ql B.p) (LevelSubgroup D n cc) (LatticeScalarExtension W0 (c := c)) :=
  twRep (DescendedBasicLattice c W0) (Ql B.p) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => invNebentypusAtPoint f u.1)
def zF (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) : LatticeScalarExtension W0 (c := c) →ₗ[Ql B.p] LatticeScalarExtension W0 (c := c) :=
  if h : (B.p : NumberField.RingOfIntegers D.K) ∈ w.asIdeal then
    scAct D (DescendedBasicLattice c W0) (Ql B.p) (lowestWeightEigenvalue (basic D) ⟨w, h⟩ π)⁻¹ (Classical.epsilon (IsUniformiserDiagonalElement ⟨w, h⟩ π)) else 0
def monoidActionAtPoint (x : FiniteAdelicGL₁₁ D) : LatticeScalarExtension W0 (c := c) →ₗ[Ql B.p] LatticeScalarExtension W0 (c := c) :=
  chS f (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) ((ArtinSoluble.Iwasawa.of (A := c.O)) (normDetCharacter D x)⁻¹) * LevelWeightDiamondAlgebra.of D c (logUnitPartLeviLowerBlockDet D n x)⁻¹) •
    scAct D (DescendedBasicLattice c W0) (Ql B.p) 1 (pPart D x)
abbrev TwistedPadicCohomology (i : ℕ) : Type := (LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc)).homology i
structure LevelOperatorChoice (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K) where
  T : PlaceOutsideLevel D n → Fin D.N → (FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc))
  U : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc))
  P : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc))
  M : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc))
  hT : ∀ w i, IsTop D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) w.1 (i.val + 1) (T w i)
  hU : ∀ w, IsUpOperator D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) w.1 (πU w) (zF W0 w.1 (πU w)) (U w)
  hP : ∀ w i, i ≤ B.b + 1 → IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) w.1 i (monoidActionAtPoint W0 f) (P w i)
  hM : ∀ w i, i ≤ B.b → IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) w.1 i (monoidActionAtPoint W0 f) (M w i)

variable {W0 f cc}
abbrev cohomologyEndomorphism (i : ℕ) (m : LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc)) :
    Module.End (Ql B.p) (TwistedPadicCohomology W0 f cc i) := (HomologicalComplex.homologyMap m i).hom
def unitPart {V : Type} [AddCommGroup V] [Module (Ql B.p) V] (T : Module.End (Ql B.p) V) : Submodule (Ql B.p) V :=
  ⨆ a : {a : Ql B.p // ‖a‖ = 1}, T.maxGenEigenspace a.1
def nilPart {V : Type} [AddCommGroup V] [Module (Ql B.p) V] (T : Module.End (Ql B.p) V) : Submodule (Ql B.p) V :=
  ⨆ a : {a : Ql B.p // ‖a‖ < 1}, T.maxGenEigenspace a.1
def UnitPartEigenspace {πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K} (o : LevelOperatorChoice W0 f cc πU) (i : ℕ) :
    Submodule (Ql B.p) (TwistedPadicCohomology W0 f cc i) :=
  ((⨅ w, unitPart (cohomologyEndomorphism i (cochainMapOfHom D (o.U w)))) ⊓ (⨅ w, unitPart (cohomologyEndomorphism i (cochainMapOfHom D (o.P w (B.b + 1)))))) ⊓
  ((⨅ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (j : Fin (B.b + 2)),
      nilPart (((-1 : Ql B.p) ^ j.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : Ql B.p)
          (((j.val * (j.val - 1) / 2 : ℕ) : ℤ) - ((j.val * B.b : ℕ) : ℤ))) • cohomologyEndomorphism i (cochainMapOfHom D (o.P w j.val)) -
        ((-1 : Ql B.p) ^ j.val * (Nat.choose (B.b + 1) j.val : Ql B.p)) • 1)) ⊓
   (⨅ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (j : Fin (B.b + 1)),
      nilPart (((-1 : Ql B.p) ^ j.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : Ql B.p)
          ((j.val * (j.val + 1) / 2 : ℕ) : ℤ)) • cohomologyEndomorphism i (cochainMapOfHom D (o.M w j.val)) -
        (Nat.choose B.b j.val : Ql B.p) • cohomologyEndomorphism i (cochainMapOfHom D (o.P w (B.b + 1)))))) ⊓
  ⨅ (w : PlaceOutsideLevel D n) (j : Fin D.N), (cohomologyEndomorphism i (cochainMapOfHom D (o.T w j))).maxGenEigenspace (f (T D c n w (j.val + 1)))

def CmpIn : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)),
  D.Neat → D.LevelSupportedAwayFromP → C.Spec2 W0 → ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → χ.Lev n → RamanujanSelberg.IsCuspForm φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f →
    ∃ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) ∧
      ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ (o : LevelOperatorChoice W0 f cc πU) (i : ℕ), i ≤ D.β →
        C.dimH2 (f.comp (evN n)) i = Module.finrank (Ql B.p) (UnitPartEigenspace o i)

def CountIn : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.Neat → D.LevelSupportedAwayFromP →
  ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → χ.Lev n → RamanujanSelberg.IsCuspForm φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f →
    ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
      ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∃ o : LevelOperatorChoice W0 f cc πU,
        (IsForm n χ φ → (∀ i < D.β, Module.finrank (Ql B.p) (UnitPartEigenspace o i) = 0) ∧
          ∀ d, IsLevelFixedDimension φ d → Module.finrank (Ql B.p) (UnitPartEigenspace o D.β) = d) ∧
        (¬ IsForm n χ φ → ∀ i ≤ D.β, Module.finrank (Ql B.p) (UnitPartEigenspace o i) = 0)

end f53in
end ArtinGalois.Fam
