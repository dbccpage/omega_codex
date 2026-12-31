import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.LevelZeroFiniteModel
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)

def LevelZeroPointHypotheses {B : Base} {D : Datum B} {c : Coef B} (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)) (χ : Arith D)
    (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) : Prop :=
  OpsIn2 ∧ GalStabIn ∧ IwasawaCompleteForOpenIdeals ∧ OpenFin ∧ D.SatisfiesStandingConditions ∧ C.Spec2 W0 ∧ χ.δ = 1 ∧
    (IsOfFinOrder χ.μ ∨ (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep)) ∧ EvS χ 0 f0 ∧
    (∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) ∧ (∀ a : f0.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) ∧
    ∃ I : ℕ → Ideal f0.range, (∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) ∧
      (∀ m, Finite (f0.range ⧸ I m)) ∧ (∀ s : ℕ → f0.range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m)

set_option maxHeartbeats 800000 in
def LevelZeroComparisonConclusion {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p} {cc : ℕ}
    {πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K} (o : OperatorChoiceAtLevel W0 f0 cc πU) : Prop :=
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

def OpsEx0c : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)) (χ : Arith D)
  (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K),
  LevelZeroPointHypotheses W0 C χ f0 → (∀ w, IsUnif (D := D) (πU w)) → ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → Nonempty (OperatorChoiceAtLevel W0 f0 cc πU)

def LevelZeroControl : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)) (χ : Arith D)
  (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K),
  LevelZeroPointHypotheses W0 C χ f0 → (∀ w, IsUnif (D := D) (πU w)) → ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ o : OperatorChoiceAtLevel W0 f0 cc πU, LevelZeroComparisonConclusion o

def Cmp0cN : Prop := OpsEx0c → LevelZeroControl → LevelZeroComparison


def P3o {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p} {cc : ℕ}
    {πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K} (o : OperatorChoiceAtLevel W0 f0 cc πU) :
    Submodule (Ql B.p) (TwistedCohomologyAtPoint W0 f0 cc D.β) :=
  (⨅ j, unitPart (B := B) (InvertibleOperatorFamilyAtLevel o D.β j)) ⊓ ⨅ k, nilPart (B := B) (TopNilpotentOperatorFamily o D.β k)

def OpsComm0c : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)) (χ : Arith D)
  (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K),
  LevelZeroPointHypotheses W0 C χ f0 → (∀ w, IsUnif (D := D) (πU w)) → ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ o : OperatorChoiceAtLevel W0 f0 cc πU,
    FiniteDimensional (Ql B.p) (TwistedCohomologyAtPoint W0 f0 cc D.β) ∧ Finite (InvertibleOperatorIndex D 0) ∧ Finite (NilpotentOperatorIndex D 0) ∧
    (∀ x y : InvertibleOperatorIndex D 0 ⊕ NilpotentOperatorIndex D 0, Commute (Sum.elim (InvertibleOperatorFamilyAtLevel o D.β) (TopNilpotentOperatorFamily o D.β) x)
      (Sum.elim (InvertibleOperatorFamilyAtLevel o D.β) (TopNilpotentOperatorFamily o D.β) y)) ∧
    ∀ (w : PlaceOutsideLevel D 0) (j : Fin D.N) (x : InvertibleOperatorIndex D 0 ⊕ NilpotentOperatorIndex D 0),
      Commute (Sum.elim (InvertibleOperatorFamilyAtLevel o D.β) (TopNilpotentOperatorFamily o D.β) x) (twistedCohomologyEnd D.β (cochainMapOfHom D (o.T w j)))

set_option maxHeartbeats 800000 in
def OrdinaryComparisonConclusion {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p} {cc : ℕ}
    {πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K} (o : OperatorChoiceAtLevel W0 f0 cc πU) : Prop :=
    ∃ (wt : (D.K →+* ℂ) → Fin D.N → ℤ) (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (σ : Representation ℂ (GL (Fin D.N) D.K) V) (Vp : Type) (_ : AddCommGroup Vp) (_ : Module (Ql B.p) Vp)
      (ρ : Representation (Ql B.p) (GL (Fin D.N) D.K) Vp) (e : Vp →ₛₗ[(B.iC : Ql B.p →+* ℂ)] V) (U : Subgroup (FiniteAdelicGL₁₁ D))
      (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))),
      ArtinGalois.RCt.IsWt wt σ ∧ Function.Bijective e ∧ (∀ γ v, e (ρ γ v) = σ γ (e v)) ∧ ArtinGalois.CuspidalCohomologyInputs.Lev D U Uw {w | D.LiesAbovePlaceSet₂ D.S0 w} ∧
      ∃ g : TwistedCohomologyAtPoint W0 f0 cc D.β →ₗ[Ql B.p] HcV D U ρ D.β,
        (∀ x ∈ P3o o, g x = 0 → x = 0) ∧
        ∀ (w : PlaceOutsideLevel D 0) (j : Fin D.N) (ϖ : (w.1.adicCompletion D.K)ˣ), RamanujanSelberg.Unif w.1 ϖ →
          ∀ t, ArtinGalois.CohomologicalHeckeSystems.IsLoc D w.1 (j.val + 1) ϖ t → ∀ φp, IsDoubleCosetHeckeOperator D U ρ t φp →
            ∀ x ∈ P3o o, g (twistedCohomologyEnd D.β (cochainMapOfHom D (o.T w j)) x) = EndHRc D U ρ φp D.β (g x)

def LevelZeroOrdinaryControl : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)) (χ : Arith D)
  (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K),
  LevelZeroPointHypotheses W0 C χ f0 → (∀ w, IsUnif (D := D) (πU w)) → ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ o : OperatorChoiceAtLevel W0 f0 cc πU, OrdinaryComparisonConclusion o

def ControlOfOrdinaryControl : Prop := OpsComm0c → LevelZeroOrdinaryControl → LevelZeroControl
end ArtinGalois.Fam
