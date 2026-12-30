import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.Integrality
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisReductions
import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.FibreComparison
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
open ArtinGalois.CohomologicalHeckeSystems
section hop
variable {B : Base} (D : Datum B) {c : Coef B} {W0 : BasicWeightData D} {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
def IsHeckeElementOperator (U' : Subgroup (FiniteAdelicGL₁₁ D)) (σ : Representation R (GL (Fin D.N) D.K) M) (s : c.O → R) (hh : RamifiedHeckeFunction D c W0)
    (ψ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ)) : Prop :=
  ∀ Rs : Finset (FiniteAdelicGL₁₁ D), (∀ x ∈ Rs, hh.h x ≠ 0) → (∀ y, hh.h y ≠ 0 → ∃! x, x ∈ Rs ∧ x⁻¹ * y ∈ LocalLevelProductSet D) →
    ∀ (F : LevelInvariantFunctions₂ D (R := R) (M := M) U') (g : FiniteAdelicGL₁₁ D),
      ((ψ.hom F : LevelInvariantFunctions₂ D (R := R) (M := M) U') : FiniteAdelicGL₁₁ D → M) g = ∑ x ∈ Rs, s (hh.h x) • (F : FiniteAdelicGL₁₁ D → M) (g * x)
end hop

def IsThTw {x : LocalCorrespondence.LF} {n : ℕ} (σ σ' : LocalCorrespondence.Irr x n) : Prop :=
  ∃ e : σ'.V ≃ₗ[ℂ] σ.V, ∀ g v, e (σ'.π g v) = σ.π (inverseTransposeHom₄ g) (e v)
def TwistedLocalIntegrality : Prop := ∀ (B : Base) (D : Datum B) (φ : RamanujanSelberg.G D.K D.N → ℂ), RamanujanSelberg.IsCuspForm φ → ArtinGalois.Aut.Sph φ →
  HasWt (basic D) φ → ∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ D.P w → ∀ σw : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N, ArtinGalois.Aut.Loc w φ σw →
  ∀ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N, (Str D w → σ' = σw) → (¬ Str D w → IsThTw σw σ') →
  ∀ (cc : ℕ) (ϖ : (LocalCorrespondence.lf w).Kˣ) (χw : (LocalCorrespondence.lf w).K →*₀ ℂ), 1 ≤ cc → ArtinGalois.CyclicBaseChangeInputs.IsChi cc ϖ χw →
    let vpi : ℝ := 1 / (w.asIdeal.ramificationIdx ℤ : ℝ)
    let s : Fin D.N → ℝ := fun k => -vpi * ∑ᶠ ι : {ι : D.K →+* Ql B.p // Ind ι w}, ((basic D).a (rs D.hFK ι.1) k : ℝ)
    let S : ℕ → ℝ := fun i => ∑ k : Fin D.N with k.val < i, s k
    let vq : ℝ := ArtinGalois.ParahoricJacquetModule.val B.iC ((LocalCorrespondence.lf w).q : ℂ)
    (∀ ω : (LocalCorrespondence.lf w).Kˣ →* ℂˣ, σ'.IsCentralCharacter ω → ArtinGalois.ParahoricJacquetModule.val B.iC (ω ϖ : ℂ) = S D.N) ∧
    ∀ (i : ℕ) (v : σ'.V) (e : ℂ), 0 < i → i < D.N → v ≠ 0 → v ∈ ArtinGalois.ParahoricJacquetModule.InvertiblePartEigenspace σ' (D.N - 1) cc ϖ χw → e ≠ 0 →
      ArtinGalois.ParahoricJacquetModule.GEv (ArtinGalois.ParahoricJacquetModule.hkJ σ' (D.N - 1) χw (ArtinGalois.CyclicBaseChangeInputs.lp i ϖ)) e v → vq * (i * (D.N - i) / 2 : ℝ) + S i ≤ ArtinGalois.ParahoricJacquetModule.val B.iC e
def TwistedIntegralityOfIntegrality : Prop := CuspFormLocalIntegrality → TwistedLocalIntegrality
def GelfandKazhdanDuality : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (σ σ' : LocalCorrespondence.Irr x n), IsThTw σ σ' → σ.IsDual σ'
def CountOpsN2 : Prop := (∀ {B : Base} (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.P2c D ∧ ArtinGalois.CuspidalCohomologyInputs.BottomDegreeDescription D) → ArtinGalois.ParahoricJacquetModule.OrdinaryEigenspaceLine → ArtinGalois.ParahoricJacquetModule.TwoBlockEigenspaceLine →
  ArtinGalois.CuspidalCohomologyInputs.GenIn → ArtinGalois.CuspidalCohomologyInputs.FlathFactorisationOpenLevel → ArtinGalois.Fam.StrongMultiplicityOneHypothesis → LocalCorrespondence.LLC → PadicComplexComparison → TwistedLocalIntegrality → GelfandKazhdanDuality → CountOps
def PadicHeckeComparison : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)),
  D.Neat → D.LevelSupportedAwayFromP → C.Spec2 W0 → ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → χ.Lev n → RamanujanSelberg.IsCuspForm φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f →
    ∃ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) ∧
      ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ (o : LevelOperatorChoice W0 f cc πU) (i : ℕ), i ≤ D.β →
        ∃ g : (Fin (C.rk n i) → Ql B.p) →ₗ[Ql B.p] TwistedPadicCohomology W0 f cc i,
          (∀ x ∈ baseChangeCycles C n (chS f) i, g x = 0 ↔ x ∈ baseChangedBoundaries C n (chS f) i) ∧
          (baseChangeCycles C n (chS f) i).map g = P3 o i ∧
          (∀ (w : PlaceOutsideLevel D n) (j : Fin D.N), ∀ x ∈ baseChangeCycles C n (chS f) i,
            g (((C.opT n (T D c n w (j.val + 1)) i).map (chS f)) *ᵥ x) = cohomologyEndomorphism i (cochainMapOfHom D (o.T w j)) (g x)) ∧
          ∀ (hh : RamifiedHeckeFunction D c W0) (ψ : FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc)),
            IsTwistedHeckeOperator W0 f cc hh ψ → ∀ x ∈ baseChangeCycles C n (chS f) i,
            g (((C.opH n hh i).map (chS f)) *ᵥ x) = cohomologyEndomorphism i (cochainMapOfHom D ψ) (g x)

def ComplexHeckeComparison : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.Neat → D.LevelSupportedAwayFromP →
  ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → χ.Lev n → RamanujanSelberg.IsCuspForm φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f →
    ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
      ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ o : LevelOperatorChoice W0 f cc πU,
      ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (σ : Representation ℂ (GL (Fin D.N) D.K) M),
        ArtinGalois.CuspidalCohomologyInputs.SigOfV D (basic D) σ →
      ∃ (U' : Subgroup (FiniteAdelicGL₁₁ D)) (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))),
        IsProd D U' Uw ∧ (∀ w, (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))) = UpLoc f cc w) ∧
        ∀ i : ℕ, ∃ e : TwistedPadicCohomology W0 f cc i →+ HcV D U' σ i,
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
            ∀ x, CohomologyEndomorphism₂ D U' σ ψ i (e x) = e (cohomologyEndomorphism i (cochainMapOfHom D ψ0) x)

def OpsPhiH : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (χ : Arith D)
  (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ), CmpHyp n χ f φ → ∀ cc U' Uw, IsAdmissibleComparisonLevel W0 f cc U' Uw →
  ∀ (Mp : Type) [AddCommGroup Mp] [Module (Ql B.p) Mp] (σp : Representation (Ql B.p) (GL (Fin D.N) D.K) Mp)
    (k : Mp ≃ₗ[Ql B.p] WeylModuleTensorSpan (WFb W0)), IsPadicCoefficientModule W0 σp k → ∀ Φ, IsPhi W0 f cc U' σp k Φ →
  ∀ (hh : RamifiedHeckeFunction D c W0) ψ0 ψ, IsTwistedHeckeOperator W0 f cc hh ψ0 → IsHeckeElementOperator D U' σp (fun a : c.O => (a : Ql B.p)) hh ψ → ψ0 ≫ Φ = Φ ≫ ψ
def IotaTrH : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (U' : Subgroup (FiniteAdelicGL₁₁ D))
  (Mp : Type) [AddCommGroup Mp] [Module (Ql B.p) Mp] (σp : Representation (Ql B.p) (GL (Fin D.N) D.K) Mp)
  (k : Mp ≃ₗ[Ql B.p] WeylModuleTensorSpan (WFb W0)), IsPadicCoefficientModule W0 σp k →
  ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (σ : Representation ℂ (GL (Fin D.N) D.K) M), ArtinGalois.CuspidalCohomologyInputs.SigOfV D (basic D) σ →
  ∀ i, ∃ e : HcV D U' σp i →+ HcV D U' σ i, Function.Bijective e ∧ (∀ (a : Ql B.p) x, e (a • x) = B.iC a • e x) ∧
    (∀ (t : FiniteAdelicGL₁₁ D) ψp ψ, IsHeckeOperatorOverRing D U' σp t ψp → IsDoubleCosetHeckeOperator₃ D U' σ t ψ → ∀ x, CohomologyEndomorphism₂ D U' σ ψ i (e x) = e (InducedCohomologyEnd D U' σp ψp i x)) ∧
    (∀ (u : FiniteAdelicGL₁₁ D) ψp ψ, IsRightTranslationOverRing D U' σp u ψp → IsRightTranslation D U' σ u ψ → ∀ x, CohomologyEndomorphism₂ D U' σ ψ i (e x) = e (InducedCohomologyEnd D U' σp ψp i x)) ∧
    ∀ (hh : RamifiedHeckeFunction D c W0) ψp ψ, IsHeckeElementOperator D U' σp (fun a : c.O => (a : Ql B.p)) hh ψp →
      IsHeckeElementOperator D U' σ (fun a : c.O => B.iC (a : Ql B.p)) hh ψ → ∀ x, CohomologyEndomorphism₂ D U' σ ψ i (e x) = e (InducedCohomologyEnd D U' σp ψp i x)
def ComplexHeckeComparisonOfOperators : Prop := ProdLevF → CoefficientModuleStable → PhiMod → CohEigQ → OpsPhiU → OpsPhiTR → OpsPhiH → IotaTrH → ComplexHeckeComparison
def CmpQCofH : Prop := ComplexHeckeComparison → PadicComplexComparison
def LocIrr : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (σ : LocalCorrespondence.Irr x n) (Uw : Subgroup (GL (Fin n) x.K)) (W : Submodule ℂ σ.V),
  IsOpen (Uw : Set (GL (Fin n) x.K)) → IsCompact (Uw : Set (GL (Fin n) x.K)) → W ≤ Fix σ Uw → (∀ t Tw, ArtinGalois.CuspidalCohomologyInputs.IsLocalHeckeOperator σ Uw t Tw → ∀ v ∈ W, ∀ h : v ∈ Fix σ Uw, (Tw ⟨v, h⟩ : σ.V) ∈ W) →
  W = ⊥ ∨ W = Fix σ Uw
def PadicHeckeComparisonOfOperators : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin → PadicHeckeComparison

def CmpHypS {B : Base} {D : Datum B} {c : Coef B} (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) : Prop :=
  D.Neat ∧ D.LevelSupportedAwayFromP ∧ IsOfFinOrder χ.μ ∧ (∀ τ, χ.m τ = 0) ∧ χ.Lev n ∧ EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)))
def PadicHeckeComparisonAtPoint : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)),
  D.Neat → D.LevelSupportedAwayFromP → C.Spec2 W0 → ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → χ.Lev n → EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) →
    ∃ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) ∧
      ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ (o : LevelOperatorChoice W0 f cc πU) (i : ℕ),
        ∃ g : (Fin (C.rk n i) → Ql B.p) →ₗ[Ql B.p] TwistedPadicCohomology W0 f cc i,
          (∀ x ∈ baseChangeCycles C n (chS f) i, g x = 0 ↔ x ∈ baseChangedBoundaries C n (chS f) i) ∧
          (baseChangeCycles C n (chS f) i).map g = P3 o i ∧
          (∀ (w : PlaceOutsideLevel D n) (j : Fin D.N), ∀ x ∈ baseChangeCycles C n (chS f) i,
            g (((C.opT n (T D c n w (j.val + 1)) i).map (chS f)) *ᵥ x) = cohomologyEndomorphism i (cochainMapOfHom D (o.T w j)) (g x)) ∧
          ∀ (hh : RamifiedHeckeFunction D c W0) (ψ : FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc)),
            IsTwistedHeckeOperator W0 f cc hh ψ → ∀ x ∈ baseChangeCycles C n (chS f) i,
            g (((C.opH n hh i).map (chS f)) *ᵥ x) = cohomologyEndomorphism i (cochainMapOfHom D ψ) (g x)

def ComplexHeckeComparisonAtPoint : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.Neat → D.LevelSupportedAwayFromP →
  ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → χ.Lev n → EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) →
    ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
      ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ o : LevelOperatorChoice W0 f cc πU,
      ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (σ : Representation ℂ (GL (Fin D.N) D.K) M),
        ArtinGalois.CuspidalCohomologyInputs.SigOfV D (basic D) σ →
      ∃ (U' : Subgroup (FiniteAdelicGL₁₁ D)) (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))),
        IsProd D U' Uw ∧ (∀ w, (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))) = UpLoc f cc w) ∧
        ∀ i : ℕ, ∃ e : TwistedPadicCohomology W0 f cc i →+ HcV D U' σ i,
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
            ∀ x, CohomologyEndomorphism₂ D U' σ ψ i (e x) = e (cohomologyEndomorphism i (cochainMapOfHom D ψ0) x)

def ProductLevelAtPoint : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (χ : Arith D)
  (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p), CmpHypS n χ f →
  ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∃ U' Uw, IsAdmissibleComparisonLevel W0 f cc U' Uw
def PhiModA : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (χ : Arith D)
  (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p), CmpHypS n χ f → ∀ cc U' Uw, IsAdmissibleComparisonLevel W0 f cc U' Uw →
  ∀ (Mp : Type) [AddCommGroup Mp] [Module (Ql B.p) Mp] (σp : Representation (Ql B.p) (GL (Fin D.N) D.K) Mp)
    (k : Mp ≃ₗ[Ql B.p] WeylModuleTensorSpan (WFb W0)), IsPadicCoefficientModule W0 σp k →
  ∃ Φ, IsPhi W0 f cc U' σp k Φ ∧ Function.Injective Φ.hom ∧
    ∀ F : LevelInvariantFunctions₂ D (R := Ql B.p) (M := Mp) U', (∃ x, Φ.hom x = F) ↔
      ∀ u ∈ LevelSubgroup D n cc, ∀ g, (F : FiniteAdelicGL₁₁ D → Mp) (g * u) = (((invNebentypusAtPoint f u)⁻¹ : (Ql B.p)ˣ) : Ql B.p) • (F : FiniteAdelicGL₁₁ D → Mp) g
def CohomologyEigenspaceAtPoint : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (χ : Arith D)
  (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p), CmpHypS n χ f → ∀ cc U' Uw, IsAdmissibleComparisonLevel W0 f cc U' Uw →
  ∀ (Mp : Type) [AddCommGroup Mp] [Module (Ql B.p) Mp] (σp : Representation (Ql B.p) (GL (Fin D.N) D.K) Mp)
    (k : Mp ≃ₗ[Ql B.p] WeylModuleTensorSpan (WFb W0)), IsPadicCoefficientModule W0 σp k → ∀ Φ, IsPhi W0 f cc U' σp k Φ → Function.Injective Φ.hom → ∀ i,
    let h : TwistedPadicCohomology W0 f cc i →ₗ[Ql B.p] HcV D U' σp i :=
      (HomologicalComplex.homologyMap ((groupCohomology.cochainsFunctor (Ql B.p) (GL (Fin D.N) D.K)).map Φ) i).hom
    Function.Injective h ∧
      LinearMap.range h = TranslationEigenspaceOverRing D U' (LevelSubgroup D n cc) σp (fun u => (((invNebentypusAtPoint f u)⁻¹ : (Ql B.p)ˣ) : Ql B.p)) i
def PhiMatchesUOperatorsAtPoint : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (χ : Arith D)
  (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p), CmpHypS n χ f → ∀ cc U' Uw, IsAdmissibleComparisonLevel W0 f cc U' Uw →
  ∀ (Mp : Type) [AddCommGroup Mp] [Module (Ql B.p) Mp] (σp : Representation (Ql B.p) (GL (Fin D.N) D.K) Mp)
    (k : Mp ≃ₗ[Ql B.p] WeylModuleTensorSpan (WFb W0)), IsPadicCoefficientModule W0 σp k → ∀ Φ, IsPhi W0 f cc U' σp k Φ →
  ∀ (w : RamanujanSelberg.Pl D.K) (hp : (B.p : 𝓞 D.K) ∈ w.asIdeal), D.LiesAbovePlaceSet₂ D.P w → ∀ (π : w.adicCompletion D.K) (ψ0 ψ t),
    IsUpOperator D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) w π (zF W0 w π) ψ0 →
    (∀ w', w' ≠ w → comp D t w' = 1) →
    comp D t w = Matrix.diagonal (fun a => if a = lastIndex₂ D then 1 else if Str D w then π else π⁻¹) →
    IsHeckeOperatorOverRing D U' σp t ψ → ψ0 ≫ Φ = (lowestWeightEigenvalue (basic D) ⟨w, hp⟩ π)⁻¹ • (Φ ≫ ψ)
def PhiMatchesTOperatorsAtPoint : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (χ : Arith D)
  (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p), CmpHypS n χ f → ∀ cc U' Uw, IsAdmissibleComparisonLevel W0 f cc U' Uw →
  ∀ (Mp : Type) [AddCommGroup Mp] [Module (Ql B.p) Mp] (σp : Representation (Ql B.p) (GL (Fin D.N) D.K) Mp)
    (k : Mp ≃ₗ[Ql B.p] WeylModuleTensorSpan (WFb W0)), IsPadicCoefficientModule W0 σp k → ∀ Φ, IsPhi W0 f cc U' σp k Φ →
  (∀ (w : PlaceOutsideLevel D n) (j : Fin D.N) (ϖ : (w.1.adicCompletion D.K)ˣ) (t : FiniteAdelicGL₁₁ D) ψ0 ψ,
    IsUnif (D := D) (ϖ : w.1.adicCompletion D.K) → IsLoc D w.1 (j.val + 1) ϖ t →
    IsTop D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) w.1 (j.val + 1) ψ0 → IsHeckeOperatorOverRing D U' σp t ψ → ψ0 ≫ Φ = Φ ≫ ψ) ∧
  ∀ (w : RamanujanSelberg.Pl D.K), D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w → ∀ (kk : ℕ) (plus : Bool) ψ0,
    (if plus then IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) w kk (monoidActionAtPoint W0 f) ψ0
      else IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) w kk (monoidActionAtPoint W0 f) ψ0) →
    ∀ (j : Fin D.r) (m : ℕ), PlaceLiesAbove w (D.q j m) → ∀ (emb : (D.q j m).adicCompletion D.F →+* w.adicCompletion D.K),
      (∀ x : D.F, emb (algebraMap D.F _ x) = baseToCompletion (D := D) w x) → ∀ (t : FiniteAdelicGL₁₁ D) ψ,
      (∀ w', w' ≠ w → comp D t w' = 1) →
      comp D t w = Matrix.diagonal (fun a : Fin D.N => if a.val < (if plus then kk else B.b + 1 + kk) then
        (if Str D w then emb (D.unif j m) else (emb (D.unif j m))⁻¹) else 1) →
      IsHeckeOperatorOverRing D U' σp t ψ → ψ0 ≫ Φ = Φ ≫ ψ
def PhiMatchesHeckeAlgebraAtPoint : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (χ : Arith D)
  (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p), CmpHypS n χ f → ∀ cc U' Uw, IsAdmissibleComparisonLevel W0 f cc U' Uw →
  ∀ (Mp : Type) [AddCommGroup Mp] [Module (Ql B.p) Mp] (σp : Representation (Ql B.p) (GL (Fin D.N) D.K) Mp)
    (k : Mp ≃ₗ[Ql B.p] WeylModuleTensorSpan (WFb W0)), IsPadicCoefficientModule W0 σp k → ∀ Φ, IsPhi W0 f cc U' σp k Φ →
  ∀ (hh : RamifiedHeckeFunction D c W0) ψ0 ψ, IsTwistedHeckeOperator W0 f cc hh ψ0 → IsHeckeElementOperator D U' σp (fun a : c.O => (a : Ql B.p)) hh ψ → ψ0 ≫ Φ = Φ ≫ ψ
def ComplexPointComparisonOfOperators : Prop := ProductLevelAtPoint → CoefficientModuleStable → PhiModA → CohomologyEigenspaceAtPoint → PhiMatchesUOperatorsAtPoint → PhiMatchesTOperatorsAtPoint → PhiMatchesHeckeAlgebraAtPoint → IotaTrH → ComplexHeckeComparisonAtPoint
def ComplexHeckeComparisonOfPoint : Prop := ComplexHeckeComparisonAtPoint → ComplexHeckeComparison
def PadicPointComparisonOfOperators : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin → PadicHeckeComparisonAtPoint
def OccurrenceOfComparison : Prop := PadicHeckeComparisonAtPoint → ComplexHeckeComparisonAtPoint → (∀ {B : Base} (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.P2c D ∧ ArtinGalois.CuspidalCohomologyInputs.BottomDegreeDescription D) → StrongMultiplicityOneHypothesis → LocalCorrespondence.LLC → OccursInAlgebraicCohomology
def PointCohomologyOfComparison : Prop := PadicHeckeComparisonAtPoint → ComplexHeckeComparisonAtPoint → (∀ {B : Base} (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.P2c D ∧ ArtinGalois.CuspidalCohomologyInputs.BottomDegreeDescription D) → StrongMultiplicityOneHypothesis → LocalCorrespondence.LLC → PtGE
def PtCuspN : Prop := PadicHeckeComparisonAtPoint → ComplexHeckeComparisonAtPoint → (∀ {B : Base} (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.P2c D ∧ ArtinGalois.CuspidalCohomologyInputs.BottomDegreeDescription D) → StrongMultiplicityOneHypothesis → LocalCorrespondence.LLC → PtCusp
def CmpHInN : Prop := PadicHeckeComparisonAtPoint → OpsIn2 → CmpHIn
def HeckeIrreducibleOfComparison : Prop := PadicHeckeComparisonAtPoint → ComplexHeckeComparisonAtPoint → TwistedLocalIntegrality → GelfandKazhdanDuality → (∀ {B : Base} (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.P2c D ∧ ArtinGalois.CuspidalCohomologyInputs.BottomDegreeDescription D) →
  ArtinGalois.ParahoricJacquetModule.OrdinaryEigenspaceLine → ArtinGalois.ParahoricJacquetModule.TwoBlockEigenspaceLine → ArtinGalois.CuspidalCohomologyInputs.GenIn → ArtinGalois.CuspidalCohomologyInputs.FlathFactorisationOpenLevel → StrongMultiplicityOneHypothesis → LocalCorrespondence.LLC → LocIrr → FormPartHeckeIrreducible
def HeckeLocalOfComparison : Prop := PadicHeckeComparisonAtPoint → ComplexHeckeComparisonAtPoint → TwistedLocalIntegrality → GelfandKazhdanDuality → (∀ {B : Base} (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.P2c D ∧ ArtinGalois.CuspidalCohomologyInputs.BottomDegreeDescription D) →
  ArtinGalois.ParahoricJacquetModule.OrdinaryEigenspaceLine → ArtinGalois.ParahoricJacquetModule.TwoBlockEigenspaceLine → ArtinGalois.CuspidalCohomologyInputs.GenIn → ArtinGalois.CuspidalCohomologyInputs.FlathFactorisationOpenLevel → StrongMultiplicityOneHypothesis → LocalCorrespondence.LLC → FormPartLocalFixedVectors
end ArtinGalois.Fam
