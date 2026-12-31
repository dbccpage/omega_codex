import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.FiniteModelCases
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
section defs
variable {B : Base} (D : Datum B)
abbrev HUc {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M)
    (i : ℕ) : Type := (LevelCochainComplex₃ D U ρ).homology i
abbrev cohomologyEndOfEnd {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M}
    (ψ : FuR D U ρ ⟶ FuR D U ρ) (i : ℕ) : Module.End R (HUc D U ρ i) :=
  (HomologicalComplex.homologyMap (cochainMapOfHom D ψ) i).hom
abbrev repCc (c : Coef B) (cc : ℕ) {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} (Lt : Submodule c.O (AmbientWeightTensorSpace W)) (ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ) :=
  twistedWeightModuleRep D c Lt (Ql B.p) 0 cc ε
abbrev algebraicCoeffRepPadic (c : Coef B) (U' : Subgroup (FiniteAdelicGL₁₁ D)) {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} (Lt : Submodule c.O (AmbientWeightTensorSpace W)) :
    Representation (Ql B.p) U' (TensorProduct c.O (Ql B.p) Lt) :=
  twRep Lt (Ql B.p) (fun u : U' => pPart D u.1) (fun _ => 1)
variable {D} in
def IsFullIntegralLattice (c : Coef B) {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} (Lt : Submodule c.O (AmbientWeightTensorSpace W)) : Prop :=
  Function.Bijective (LinearMap.liftBaseChange (Ql B.p) Lt.subtype)
def ClassAt (c : Coef B) (cc : ℕ) {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} (Lt : Submodule c.O (AmbientWeightTensorSpace W)) (ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ) (U' : Subgroup (FiniteAdelicGL₁₁ D))
    (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) : Prop :=
  IsFullIntegralLattice c Lt ∧ TwIsAct Lt (Ql B.p) (fun u : LevelSubgroup D 0 cc => pPart D u.1) (fun u => ε u.1) ∧
    ArtinGalois.CuspidalCohomologyInputs.Lev D U' Uw {w | D.LiesAbovePlaceSet₂ D.S0 w} ∧ U' ≤ LevelSubgroup D 0 cc ∧ ∀ u ∈ U', ε u = 1
end defs

set_option maxHeartbeats 800000 in
def HidaControlFinOrder : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)) (χ : Arith D)
  (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K),
  LevelZeroPointHypotheses W0 C χ f0 → IsOfFinOrder χ.μ → (∀ w, IsUnif (D := D) (πU w)) → ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ o : OperatorChoiceAtLevel W0 f0 cc πU,
    ∃ (lam : RegularWeightTuple D) (W : LowestWeightDataChoice D lam) (Lt : Submodule c.O (AmbientWeightTensorSpace W)) (ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ) (U' : Subgroup (FiniteAdelicGL₁₁ D))
      (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))),
      ClassAt D c cc Lt ε U' Uw ∧
      ∃ T' : PlaceOutsideLevel D 0 → Fin D.N → (FuR D (LevelSubgroup D 0 cc) (repCc D c cc Lt ε) ⟶ FuR D (LevelSubgroup D 0 cc) (repCc D c cc Lt ε)),
        (∀ w j, IsTop D (LevelSubgroup D 0 cc) (repCc D c cc Lt ε) w.1 (j.val + 1) (T' w j)) ∧
        ∃ h : TwistedCohomologyAtPoint W0 f0 cc D.β →ₗ[Ql B.p] HUc D (LevelSubgroup D 0 cc) (repCc D c cc Lt ε) D.β,
          (∀ x ∈ P3o o, h x = 0 → x = 0) ∧
          ∀ (w : PlaceOutsideLevel D 0) (j : Fin D.N), ∀ x ∈ P3o o,
            h (twistedCohomologyEnd D.β (cochainMapOfHom D (o.T w j)) x) = cohomologyEndOfEnd D (T' w j) D.β (h x)

def ControlProductLevelRestriction : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (cc : ℕ) (lam : RegularWeightTuple D) (W : LowestWeightDataChoice D lam) (Lt : Submodule c.O (AmbientWeightTensorSpace W))
  (ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ) (U' : Subgroup (FiniteAdelicGL₁₁ D)) (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))),
  ClassAt D c cc Lt ε U' Uw →
    TwIsAct Lt (Ql B.p) (fun u : U' => pPart D u.1) (fun _ => 1) ∧
    ∀ i : ℕ, ∃ h : HUc D (LevelSubgroup D 0 cc) (repCc D c cc Lt ε) i →ₗ[Ql B.p] HUc D U' (algebraicCoeffRepPadic D c U' Lt) i,
      Function.Injective h ∧
      ∀ (w : PlaceOutsideLevel D 0) (j : Fin D.N) (T : FuR D (LevelSubgroup D 0 cc) (repCc D c cc Lt ε) ⟶ FuR D (LevelSubgroup D 0 cc) (repCc D c cc Lt ε)),
        IsTop D (LevelSubgroup D 0 cc) (repCc D c cc Lt ε) w.1 (j.val + 1) T →
        ∃ T' : FuR D U' (algebraicCoeffRepPadic D c U' Lt) ⟶ FuR D U' (algebraicCoeffRepPadic D c U' Lt), IsTop D U' (algebraicCoeffRepPadic D c U' Lt) w.1 (j.val + 1) T' ∧
          ∀ x, h (cohomologyEndOfEnd D T i x) = cohomologyEndOfEnd D T' i (h x)

set_option maxHeartbeats 800000 in
def ControlIntegralFormComparison : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (lam : RegularWeightTuple D) (W : LowestWeightDataChoice D lam) (Lt : Submodule c.O (AmbientWeightTensorSpace W))
  (U' : Subgroup (FiniteAdelicGL₁₁ D)) (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))),
  IsFullIntegralLattice c Lt → ArtinGalois.CuspidalCohomologyInputs.Lev D U' Uw {w | D.LiesAbovePlaceSet₂ D.S0 w} →
  TwIsAct Lt (Ql B.p) (fun u : U' => pPart D u.1) (fun _ => 1) →
    ∃ (wt : (D.K →+* ℂ) → Fin D.N → ℤ) (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (σ : Representation ℂ (GL (Fin D.N) D.K) V) (Vp : Type) (_ : AddCommGroup Vp) (_ : Module (Ql B.p) Vp)
      (ρ : Representation (Ql B.p) (GL (Fin D.N) D.K) Vp) (e : Vp →ₛₗ[(B.iC : Ql B.p →+* ℂ)] V),
      ArtinGalois.RCt.IsWt wt σ ∧ Function.Bijective e ∧ (∀ γ v, e (ρ γ v) = σ γ (e v)) ∧
      ∀ i : ℕ, ∃ h : HUc D U' (algebraicCoeffRepPadic D c U' Lt) i →ₗ[Ql B.p] HcV D U' ρ i, Function.Injective h ∧
        ∀ (w : PlaceOutsideLevel D 0) (j : Fin D.N) (T : FuR D U' (algebraicCoeffRepPadic D c U' Lt) ⟶ FuR D U' (algebraicCoeffRepPadic D c U' Lt)),
          IsTop D U' (algebraicCoeffRepPadic D c U' Lt) w.1 (j.val + 1) T →
          ∀ (ϖ : (w.1.adicCompletion D.K)ˣ), RamanujanSelberg.Unif w.1 ϖ →
          ∀ t, ArtinGalois.CohomologicalHeckeSystems.IsLoc D w.1 (j.val + 1) ϖ t → ∀ φp, IsDoubleCosetHeckeOperator D U' ρ t φp →
            ∀ x, h (cohomologyEndOfEnd D T i x) = EndHRc D U' ρ φp i (h x)


def OrdinaryControlFinOrderOfParts : Prop := HidaControlFinOrder → ControlProductLevelRestriction → ControlIntegralFormComparison → OrdinaryControlFinOrder
end ArtinGalois.Fam
