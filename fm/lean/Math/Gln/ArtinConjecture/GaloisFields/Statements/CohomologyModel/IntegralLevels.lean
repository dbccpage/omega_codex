import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.WeightSumZero
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGalois.HarmonicCochainModel
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
def ModelExistsIntegralLevel : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type} [AddCommGroup V]
  [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V), ArtinGalois.RCt.IsWt wt σ →
  ∀ U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N), Lev D U Uw S → (∀ w, Uw w ≤ RamanujanSelberg.KO w D.N) →
  Sph f.φ → (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → (∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) →
  ∃ M : CohomologyModelData D Uw S A, M.l.ex = 0 ∧ ∀ i, ∃ E : HcV D U σ i →+ AutomorphicCohomology.coefficientCohomology M.a (AutomorphicCohomology.matRep M.Wl) (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K (M.n + 1)) i,
    Function.Injective E ∧ (∀ (c : ℂ) x, E (c • x) = algebraMap ℂ M.T c • E x) ∧
    (∀ x, x ∈ GeneralisedHeckeEigenspace₂ D U σ S A i ↔ E x ∈ X1 M i) ∧ (∀ y ∈ X1 M i, ∃ x, E x = y) ∧
    ∀ w ∈ S, ∀ (t : FiniteAdelicGL₁₁ D) (tw : GL (Fin D.N) (w.adicCompletion D.K)) (φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)),
      (∀ w' : RamanujanSelberg.Pl D.K, w' ≠ w → comp D t w' = 1) → comp D t w = tw.val → IsDoubleCosetHeckeOperator₃ D U σ t φ →
      ∃ ψ, IsLocalHeckeOperatorOnCoefficients M w tw ψ ∧ ∀ x, E (CohomologyEndomorphism₂ D U σ φ i x) = opW M ψ i (E x)
def IntegralLevelModelOfWeightSumZero : Prop := ArtinGalois.RCt.GeneralLinearGeometryStatement → WtZero → ModelExistsIntegralLevel
end ArtinGalois.HarmonicCochainModel
