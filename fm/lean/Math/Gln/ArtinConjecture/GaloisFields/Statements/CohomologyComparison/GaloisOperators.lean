import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.OccurrenceAndCuspidalPoints
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
open ArtinGalois.CohomologicalHeckeSystems
def IsGalOpF {B : Base} {D : Datum B} {c : Coef B} (W0 : BasicWeightData D) {n : ℕ} (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (cc : ℕ)
    (γ : DworkFamily.St.AbsGaloisRat) (hγ : GalK D γ) (hγ' : GalK D γ⁻¹)
    (φ : Rep.res (gK D γ⁻¹ hγ') (FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc)) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc)) : Prop :=
  ∀ (a : IsDedekindDomain.FiniteAdeleRing (𝓞 D.K) D.K ≃+* IsDedekindDomain.FiniteAdeleRing (𝓞 D.K) D.K)
    (P : AmbientWeightTensorSpace (WFb W0) →ₗ[Ql B.p] AmbientWeightTensorSpace (WFb W0)) (hP : ∀ x ∈ DescendedBasicLattice c W0, P x ∈ DescendedBasicLattice c W0),
    (∀ x : D.K, a (algebraMap D.K _ x) = algebraMap D.K _ (gRes D γ hγ x)) → Continuous a → IsPermV D W0 γ hγ P →
    ∀ F g, (φ.hom.toLinearMap F).1 (gA D a γ g) =
      LinearMap.baseChange (Ql B.p) ((P.restrictScalars c.O).restrict hP) (F.1 g)
def PadicGaloisComparisonAtPoint : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)),
  D.Neat → D.LevelSupportedAwayFromP → C.Spec2 W0 → ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → χ.Lev n → EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) →
    ∃ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) ∧
      ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ (o : LevelOperatorChoice W0 f cc πU) (i : ℕ),
        ∃ g : (Fin (C.rk n i) → Ql B.p) →ₗ[Ql B.p] TwistedPadicCohomology W0 f cc i,
          (∀ x ∈ baseChangeCycles C n (chS f) i, g x = 0 ↔ x ∈ baseChangedBoundaries C n (chS f) i) ∧
          (baseChangeCycles C n (chS f) i).map g = P3 o i ∧
          (∀ (w : PlaceOutsideLevel D n) (j : Fin D.N), ∀ x ∈ baseChangeCycles C n (chS f) i,
            g (((C.opT n (T D c n w (j.val + 1)) i).map (chS f)) *ᵥ x) = cohomologyEndomorphism i (cochainMapOfHom D (o.T w j)) (g x)) ∧
          (∀ (hh : RamifiedHeckeFunction D c W0) (ψ : FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc)),
            IsTwistedHeckeOperator W0 f cc hh ψ → ∀ x ∈ baseChangeCycles C n (chS f) i,
            g (((C.opH n hh i).map (chS f)) *ᵥ x) = cohomologyEndomorphism i (cochainMapOfHom D ψ) (g x)) ∧
          ∀ (γ : DworkFamily.St.AbsGaloisRat) (hγ : GalK D γ) (hγ' : GalK D γ⁻¹) (φ : Rep.res (gK D γ⁻¹ hγ') (FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc)) ⟶
              FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc)),
            IsGalOpF W0 f cc γ hγ hγ' φ → ∀ x ∈ baseChangeCycles C n (chS f) i,
            g (((C.opG n γ i).map (chS f)) *ᵥ x) = (groupCohomology.map (gK D γ⁻¹ hγ') φ i).hom (g x)
def ComplexGaloisComparisonAtPoint : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.Neat → D.LevelSupportedAwayFromP →
  ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → χ.Lev n → EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) →
    ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
      ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ o : LevelOperatorChoice W0 f cc πU,
      ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (σ : Representation ℂ (GL (Fin D.N) D.K) M),
        ArtinGalois.CuspidalCohomologyInputs.SigOfV D (basic D) σ →
      ∃ (U' : Subgroup (FiniteAdelicGL₁₁ D)) (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))),
        IsProd D U' Uw ∧ (∀ w, (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))) = UpLoc f cc w) ∧
        ∃ E : ∀ i : ℕ, TwistedPadicCohomology W0 f cc i →+ HcV D U' σ i,
        (∀ i : ℕ, let e := E i;
          Function.Injective e ∧ (∀ (a : Ql B.p) x, e (a • x) = B.iC a • e x) ∧
          Set.range e = (RightTranslationEigenspace D U' (LevelSubgroup D n cc) σ (inverseNebentypusValue f) i : Set (HcV D U' σ i)) ∧
          (∀ (w : PlaceOutsideLevel D n) (j : Fin D.N) (ϖ : (w.1.adicCompletion D.K)ˣ) (t : FiniteAdelicGL₁₁ D)
              (ψ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ)),
            IsUnif (D := D) (ϖ : w.1.adicCompletion D.K) → IsLoc D w.1 (j.val + 1) ϖ t → IsDoubleCosetHeckeOperator₃ D U' σ t ψ →
            ∀ x, CohomologyEndomorphism₂ D U' σ ψ i (e x) = e (cohomologyEndomorphism i (cochainMapOfHom D (o.T w j)) x)) ∧
          (∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}) (hp : (B.p : 𝓞 D.K) ∈ w.1.asIdeal) (t : FiniteAdelicGL₁₁ D)
              (ψ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ)),
            (∀ w', w' ≠ w.1 → comp D t w' = 1) →
            comp D t w.1 = Matrix.diagonal (fun a => if a = lastIndex₂ D then 1 else if Str D w.1 then πU w else (πU w)⁻¹) →
            IsDoubleCosetHeckeOperator₃ D U' σ t ψ →
            ∀ x, CohomologyEndomorphism₂ D U' σ ψ i (e x) = B.iC (lowestWeightEigenvalue (basic D) ⟨w.1, hp⟩ (πU w)) • e (cohomologyEndomorphism i (cochainMapOfHom D (o.U w)) x)) ∧
          (∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (k : ℕ) (plus : Bool), (if plus then k ≤ B.b + 1 else k ≤ B.b) →
            ∀ (j : Fin D.r) (m : ℕ), PlaceLiesAbove w.1 (D.q j m) → ∀ (emb : (D.q j m).adicCompletion D.F →+* w.1.adicCompletion D.K),
              (∀ x : D.F, emb (algebraMap D.F _ x) = baseToCompletion (D := D) w.1 x) →
            ∀ (t : FiniteAdelicGL₁₁ D) (ψ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ)),
              (∀ w', w' ≠ w.1 → comp D t w' = 1) →
              comp D t w.1 = Matrix.diagonal (fun a : Fin D.N => if a.val < (if plus then k else B.b + 1 + k) then
                (if Str D w.1 then emb (D.unif j m) else (emb (D.unif j m))⁻¹) else 1) →
              IsDoubleCosetHeckeOperator₃ D U' σ t ψ →
              ∀ x, CohomologyEndomorphism₂ D U' σ ψ i (e x) = e (cohomologyEndomorphism i (cochainMapOfHom D (if plus then o.P w k else o.M w k)) x)) ∧
          ∀ (hh : RamifiedHeckeFunction D c W0) (ψ0 : FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc))
              (ψ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ)),
            IsTwistedHeckeOperator W0 f cc hh ψ0 → IsHeckeElementOperator D U' σ (fun a : c.O => B.iC (a : Ql B.p)) hh ψ →
            ∀ x, CohomologyEndomorphism₂ D U' σ ψ i (e x) = e (cohomologyEndomorphism i (cochainMapOfHom D ψ0) x)) ∧
        ∀ (γ : DworkFamily.St.AbsGaloisRat) (hγ : GalK D γ) (hγ' : GalK D γ⁻¹) (φp : Rep.res (gK D γ⁻¹ hγ') (FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc)) ⟶
            FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc)),
          IsGalOpF W0 f cc γ hγ hγ' φp → ∃ α Ah J ψ, ArtinGalois.CuspidalCohomologyInputs.IsGamDat D U' σ γ⁻¹ α Ah J ψ ∧
            ∀ (i : ℕ) x, E i ((groupCohomology.map (gK D γ⁻¹ hγ') φp i).hom x) = (groupCohomology.map α ψ i).hom (E i x)
def PadicGaloisComparisonOfOperators : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin → PadicGaloisComparisonAtPoint
def ComplexGaloisComparisonOfHecke : Prop := ComplexHeckeComparisonAtPoint → ProductLevelAtPoint → CoefficientModuleStable → PhiModA → IotaTrH → GalStabIn → ComplexGaloisComparisonAtPoint
def SgnCmpN : Prop := OpsIn2 → OpsPMF → MuZero → PadicGaloisComparisonAtPoint → ComplexGaloisComparisonAtPoint → TwistedLocalIntegrality → GelfandKazhdanDuality →
  (∀ {B : Base} (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.P2c D ∧ ArtinGalois.CuspidalCohomologyInputs.BottomDegreeDescription D) → ArtinGalois.ParahoricJacquetModule.OrdinaryEigenspaceLine → ArtinGalois.ParahoricJacquetModule.TwoBlockEigenspaceLine → ArtinGalois.CuspidalCohomologyInputs.GenIn →
  ArtinGalois.CuspidalCohomologyInputs.FlathFactorisationOpenLevel → StrongMultiplicityOneHypothesis → LocalCorrespondence.LLC → GalStabIn → SgnCmp
end ArtinGalois.Fam
