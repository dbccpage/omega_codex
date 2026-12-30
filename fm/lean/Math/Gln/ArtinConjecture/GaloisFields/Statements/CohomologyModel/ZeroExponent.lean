import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.Basic
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGalois.HarmonicCochainModel
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
def C1z : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type} [AddCommGroup V]
  [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V), ArtinGalois.RCt.IsWt wt σ →
  ∀ U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N), Lev D U Uw S → Sph f.φ →
  (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → (∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) →
  ∃ M : CohomologyModelData D Uw S A, M.l.ex = 0 ∧ ∀ i, ∃ E : HcV D U σ i →+ AutomorphicCohomology.coefficientCohomology M.a (AutomorphicCohomology.matRep M.Wl) (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K (M.n + 1)) i,
    Function.Injective E ∧ (∀ (c : ℂ) x, E (c • x) = algebraMap ℂ M.T c • E x) ∧
    (∀ x, x ∈ GeneralisedHeckeEigenspace₂ D U σ S A i ↔ E x ∈ X1 M i) ∧ (∀ y ∈ X1 M i, ∃ x, E x = y) ∧
    ∀ w ∈ S, ∀ (t : FiniteAdelicGL₁₁ D) (tw : GL (Fin D.N) (w.adicCompletion D.K)) (φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)),
      (∀ w' : RamanujanSelberg.Pl D.K, w' ≠ w → comp D t w' = 1) → comp D t w = tw.val → IsDoubleCosetHeckeOperator₃ D U σ t φ →
      ∃ ψ, IsLocalHeckeOperatorOnCoefficients M w tw ψ ∧ ∀ x, E (CohomologyEndomorphism₂ D U σ φ i x) = opW M ψ i (E x)
def C4z : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) Uw S A (M : CohomologyModelData D Uw S A), M.l.ex = 0 → ∀ i : ℕ,
  ∃ infl : AutomorphicCohomology.coefficientCohomology M.a (AutomorphicCohomology.matRep M.Wl) (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K (M.n + 1)) i →ₗ[M.T] AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i,
    Set.InjOn infl (X1 M i) ∧ (∀ x ∈ X1 M i, infl x ∈ X2 M i) ∧
    ((i = 0 ∨ X1 M (i - 1) = ⊥) → ∀ y ∈ X2 M i, ∃ x ∈ X1 M i, infl x = y) ∧
    ∀ w ∈ S, ∀ tw ψ, IsLocalHeckeOperatorOnCoefficients M w tw ψ → ∃ ψ', IsLocalHeckeOperatorOnFunctions M w tw ψ' ∧ ∀ x ∈ X1 M i, infl (opW M ψ i x) = opG M ψ' i (infl x)
def C3z : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) U Uw S A (M : CohomologyModelData D Uw S A) (f : RamanujanSelberg.Form D.K) (hn : f.n = D.N)
  (hS : S.Finite), M.l.ex = 0 → Lev D U Uw S → Sph f.φ → (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) →
  (∀ i < D.β, X3 M i = ⊥) ∧ (∀ w ∈ S, ∀ tw, ∀ y ∈ X3 M D.β, M.u.M.π.asAlgebraHom (hkG M w tw) y ∈ X3 M D.β) ∧
  ∀ σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N, (∀ w, Loc w (hn ▸ f.φ) (σw w)) →
    ∃ e3 : X3 M D.β ≃ₗ[ℂ] (⨂[ℂ] w : hS.toFinset, Fix (σw w) (Uw w)),
      ∀ (w : hS.toFinset) tw (Tw : Fix (σw w) (Uw w) →ₗ[ℂ] Fix (σw w) (Uw w)), IsLocalHeckeOperator (σw w) (Uw w) tw Tw →
        ∀ y y' : X3 M D.β, (y' : M.u.M.Y) = M.u.M.π.asAlgebraHom (hkG M w.1 tw) y →
          e3 y' = PiTensorProduct.map (Function.update (fun _ => LinearMap.id) w Tw) (e3 y)
def Core2Of2 : Prop := C1z → C2a → C2b → C3z → C4z → ArtinGalois.CuspidalOccurrence.OccurrenceForSatakeEquivalentForm
end ArtinGalois.HarmonicCochainModel
