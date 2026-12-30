import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.CountOperators
import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.BottomDegree
import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.HeckeCohomology
import Gln.ArtinConjecture.GaloisFields.Statements.LocalLemmas.JacquetModules
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
open ArtinGalois.CohomologicalHeckeSystems
section cmp
variable {B : Base} (D : Datum B)
def InLocalLevelSubgroup (n cc : ℕ) (w : RamanujanSelberg.Pl D.K) (g : GL (Fin D.N) (w.adicCompletion D.K)) : Prop :=
  (D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → g ∈ Ucg (D := D) w) ∧ (D.LiesAbovePlaceSet₂ D.P w → g ∈ BlockCongruenceSubgroup D w (D.N - 1) cc) ∧
    (D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w → g ∈ BlockCongruenceSubgroup D w (B.b + 1) 1) ∧ (¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ n) w → g ∈ IntegralGeneralLinear₃ D w)
variable {D}
def UpLoc {c : Coef B} {n : ℕ} (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (cc : ℕ) (w : RamanujanSelberg.Pl D.K) : Set (GL (Fin D.N) (w.adicCompletion D.K)) :=
  {g | InLocalLevelSubgroup D n cc w g ∧ ∀ x : FiniteAdelicGL₁₁ D, IsLocAt D w g.val x → invNebentypusAtPoint f x = 1}
def inverseNebentypusValue {c : Coef B} {n : ℕ} (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (u : FiniteAdelicGL₁₁ D) : ℂ := B.iC (((invNebentypusAtPoint f u)⁻¹ : (Ql B.p)ˣ) : Ql B.p)
variable (D)
variable {M : Type} [AddCommGroup M] [Module ℂ M]
def IsRightTranslation (U' : Subgroup (FiniteAdelicGL₁₁ D)) (σ : Representation ℂ (GL (Fin D.N) D.K) M) (u : FiniteAdelicGL₁₁ D)
    (ψ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ)) : Prop :=
  ∀ (F : LevelInvariantFunctions₂ D (R := ℂ) (M := M) U') (g : FiniteAdelicGL₁₁ D),
    ((ψ.hom F : LevelInvariantFunctions₂ D (R := ℂ) (M := M) U') : FiniteAdelicGL₁₁ D → M) g = (F : FiniteAdelicGL₁₁ D → M) (g * u)
def RightTranslationEigenspace (U' U : Subgroup (FiniteAdelicGL₁₁ D)) (σ : Representation ℂ (GL (Fin D.N) D.K) M) (ε : FiniteAdelicGL₁₁ D → ℂ) (i : ℕ) :
    Submodule ℂ (HcV D U' σ i) :=
  ⨅ (u : FiniteAdelicGL₁₁ D) (_ : u ∈ U) (ψ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ)) (_ : IsRightTranslation D U' σ u ψ),
    LinearMap.ker (CohomologyEndomorphism₂ D U' σ ψ i - ε u • (1 : HcV D U' σ i →ₗ[ℂ] HcV D U' σ i))
end cmp

def PadicComplexComparison : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.Neat → D.LevelSupportedAwayFromP →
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
              ∀ x, CohomologyEndomorphism₂ D U' σ ψ i (e x) = e (cohomologyEndomorphism i (cochainMapOfHom D (if plus then o.P w k else o.M w k)) x))

def CuspFormLocalIntegrality : Prop := ∀ (B : Base) (D : Datum B) (φ : RamanujanSelberg.G D.K D.N → ℂ), RamanujanSelberg.IsCuspForm φ → ArtinGalois.Aut.Sph φ →
  HasWt (basic D) φ → ∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ D.P w → ∀ σw : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N, ArtinGalois.Aut.Loc w φ σw →
  ∀ (cc : ℕ) (ϖ : (LocalCorrespondence.lf w).Kˣ) (χw : (LocalCorrespondence.lf w).K →*₀ ℂ), 1 ≤ cc → ArtinGalois.CyclicBaseChangeInputs.IsChi cc ϖ χw →
    let vpi : ℝ := 1 / (w.asIdeal.ramificationIdx ℤ : ℝ)
    let s : Fin D.N → ℝ := fun k => -vpi * ∑ᶠ ι : {ι : D.K →+* Ql B.p // Ind ι w}, ((basic D).a (rs D.hFK ι.1) k : ℝ)
    let S : ℕ → ℝ := fun i => ∑ k : Fin D.N with k.val < i, s k
    let vq : ℝ := ArtinGalois.ParahoricJacquetModule.val B.iC ((LocalCorrespondence.lf w).q : ℂ)
    (∀ ω : (LocalCorrespondence.lf w).Kˣ →* ℂˣ, σw.IsCentralCharacter ω → ArtinGalois.ParahoricJacquetModule.val B.iC (ω ϖ : ℂ) = S D.N) ∧
    ∀ (i : ℕ) (v : σw.V) (e : ℂ), 0 < i → i < D.N → v ≠ 0 → v ∈ ArtinGalois.ParahoricJacquetModule.InvertiblePartEigenspace σw (D.N - 1) cc ϖ χw → e ≠ 0 →
      ArtinGalois.ParahoricJacquetModule.GEv (ArtinGalois.ParahoricJacquetModule.hkJ σw (D.N - 1) χw (ArtinGalois.CyclicBaseChangeInputs.lp i ϖ)) e v → vq * (i * (D.N - i) / 2 : ℝ) + S i ≤ ArtinGalois.ParahoricJacquetModule.val B.iC e
end ArtinGalois.Fam
