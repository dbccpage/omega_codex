import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.FiniteModelCases
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)

abbrev twistedWeightRep {B : Base} {D : Datum B} (c : Coef B) {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam) (ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ) (cc : ℕ) :
    Representation (Ql B.p) (LevelSubgroup D 0 cc) (TensorProduct (CoeffIntegerSubring c) (Ql B.p) (WeylModuleLattice (CoeffIntegerSubring c) W)) :=
  twRep (WeylModuleLattice (CoeffIntegerSubring c) W) (Ql B.p) (fun u : LevelSubgroup D 0 cc => pPart D u.1) (fun u => ε u.1)

set_option maxHeartbeats 800000 in
def TwistedCohomologyEmbedding : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p), χ.δ = 1 →
    (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) → EvS χ 0 f0 →
    (∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : f0.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal f0.range, (∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite (f0.range ⧸ I m)) →
    (∀ s : ℕ → f0.range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    ∃ (W : LowestWeightDataChoice D (lamOf χ)) (ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ) (cc : ℕ) (U : Subgroup (FiniteAdelicGL₁₁ D))
      (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))),
      TwIsAct (WeylModuleLattice (CoeffIntegerSubring c) W) (Ql B.p) (fun u : LevelSubgroup D 0 cc => pPart D u.1) (fun u => ε u.1) ∧
      ArtinGalois.CuspidalCohomologyInputs.Lev D U Uw {w | D.LiesAbovePlaceSet₂ D.S0 w} ∧ U ≤ LevelSubgroup D 0 cc ∧ (∀ u ∈ U, ε u = 1) ∧
      ∃ E1 : MatrixComplexCohomology (fun i => ((C.d 0 i).map f0.rangeRestrict).map f0.range.subtype) D.β →ₗ[Ql B.p]
          (LevelCochainComplex₃ D (LevelSubgroup D 0 cc) (twistedWeightRep c W ε cc)).homology D.β,
        Function.Injective E1 ∧
        ∀ (w : PlaceOutsideLevel D 0) (j : Fin D.N), ∃ ψ, IsTop D (LevelSubgroup D 0 cc) (twistedWeightRep c W ε cc) w.1 (j.val + 1) ψ ∧
          ∀ (h : IsCM (fun i => ((C.d 0 i).map f0.rangeRestrict).map f0.range.subtype)
              (fun i => ((C.d 0 i).map f0.rangeRestrict).map f0.range.subtype)
              (fun i => ((C.opT 0 (T D c 0 w (j.val + 1)) i).map f0.rangeRestrict).map f0.range.subtype)) z,
            E1 (cohomologyMapOfChainMap h D.β z) = (HomologicalComplex.homologyMap (cochainMapOfHom D ψ) D.β).hom (E1 z)

set_option maxHeartbeats 800000 in
def ProductLevelComparison : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (lam : RegularWeightTuple D) (W : LowestWeightDataChoice D lam) (ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ) (cc : ℕ)
    (U : Subgroup (FiniteAdelicGL₁₁ D)) (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))), D.SatisfiesStandingConditions →
    (∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) →
    TwIsAct (WeylModuleLattice (CoeffIntegerSubring c) W) (Ql B.p) (fun u : LevelSubgroup D 0 cc => pPart D u.1) (fun u => ε u.1) →
    ArtinGalois.CuspidalCohomologyInputs.Lev D U Uw {w | D.LiesAbovePlaceSet₂ D.S0 w} → U ≤ LevelSubgroup D 0 cc → (∀ u ∈ U, ε u = 1) →
    ∃ (wt : (D.K →+* ℂ) → Fin D.N → ℤ) (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (σ : Representation ℂ (GL (Fin D.N) D.K) V) (Vp : Type) (_ : AddCommGroup Vp) (_ : Module (Ql B.p) Vp)
      (ρ : Representation (Ql B.p) (GL (Fin D.N) D.K) Vp) (e : Vp →ₛₗ[(B.iC : Ql B.p →+* ℂ)] V),
      ArtinGalois.RCt.IsWt wt σ ∧ Function.Bijective e ∧ (∀ γ v, e (ρ γ v) = σ γ (e v)) ∧
      ∃ E2 : (LevelCochainComplex₃ D (LevelSubgroup D 0 cc) (twistedWeightRep c W ε cc)).homology D.β →ₗ[Ql B.p] HcV D U ρ D.β,
        Function.Injective E2 ∧
        ∀ (w : PlaceOutsideLevel D 0) (j : Fin D.N) ψ, IsTop D (LevelSubgroup D 0 cc) (twistedWeightRep c W ε cc) w.1 (j.val + 1) ψ →
          ∀ (ϖ : (w.1.adicCompletion D.K)ˣ), RamanujanSelberg.Unif w.1 ϖ →
          ∀ t, ArtinGalois.CohomologicalHeckeSystems.IsLoc D w.1 (j.val + 1) ϖ t → ∀ φp, IsDoubleCosetHeckeOperator D U ρ t φp →
            ∀ x, E2 ((HomologicalComplex.homologyMap (cochainMapOfHom D ψ) D.β).hom x) = EndHRc D U ρ φp D.β (E2 x)

set_option maxHeartbeats 800000 in
def ProductLevelCohomologyEmbedding : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p), χ.δ = 1 →
    (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) → EvS χ 0 f0 →
    (∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : f0.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal f0.range, (∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite (f0.range ⧸ I m)) →
    (∀ s : ℕ → f0.range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    ∃ (wt : (D.K →+* ℂ) → Fin D.N → ℤ) (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (σ : Representation ℂ (GL (Fin D.N) D.K) V) (Vp : Type) (_ : AddCommGroup Vp) (_ : Module (Ql B.p) Vp)
      (ρ : Representation (Ql B.p) (GL (Fin D.N) D.K) Vp) (e : Vp →ₛₗ[(B.iC : Ql B.p →+* ℂ)] V) (U : Subgroup (FiniteAdelicGL₁₁ D))
      (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))),
      ArtinGalois.RCt.IsWt wt σ ∧ Function.Bijective e ∧ (∀ γ v, e (ρ γ v) = σ γ (e v)) ∧ ArtinGalois.CuspidalCohomologyInputs.Lev D U Uw {w | D.LiesAbovePlaceSet₂ D.S0 w} ∧
      ∃ E : MatrixComplexCohomology (fun i => ((C.d 0 i).map f0.rangeRestrict).map f0.range.subtype) D.β →ₗ[Ql B.p] HcV D U ρ D.β,
        Function.Injective E ∧
        ∀ (w : PlaceOutsideLevel D 0) (j : Fin D.N) (ϖ : (w.1.adicCompletion D.K)ˣ), RamanujanSelberg.Unif w.1 ϖ →
          ∀ t, ArtinGalois.CohomologicalHeckeSystems.IsLoc D w.1 (j.val + 1) ϖ t → ∀ φp, IsDoubleCosetHeckeOperator D U ρ t φp →
            ∀ (h : IsCM (fun i => ((C.d 0 i).map f0.rangeRestrict).map f0.range.subtype)
                (fun i => ((C.d 0 i).map f0.rangeRestrict).map f0.range.subtype)
                (fun i => ((C.opT 0 (T D c 0 w (j.val + 1)) i).map f0.rangeRestrict).map f0.range.subtype)) z,
              E (cohomologyMapOfChainMap h D.β z) = EndHRc D U ρ φp D.β (E z)


def FiniteModelOfEmbedding : Prop := TwistedCohomologyEmbedding → ProductLevelComparison → FinModel0cR
end ArtinGalois.Fam
