import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.IntegralLevels
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.HarmonicCochainModel
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs ArtinGalois.Aut
def LevConjH : Prop := ∀ {B : Base} (D : Datum B) {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ (GL (Fin D.N) D.K) V) U Uw S (A : RamanujanSelberg.Pl D.K → Multiset ℂ), Lev D U Uw S →
  ∃ (g : FiniteAdelicGL₁₁ D) (U' : Subgroup (FiniteAdelicGL₁₁ D)) (Uw' : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))), (∀ w ∉ S, comp D g w = 1) ∧ Lev D U' Uw' S ∧ (∀ w, Uw' w ≤ RamanujanSelberg.KO w D.N) ∧ (∀ w ∉ S, Uw' w = Uw w) ∧
    (∃ e : ∀ i, HcV D U σ i ≃ₗ[ℂ] HcV D U' σ i, (∀ i, (GeneralisedHeckeEigenspace₂ D U σ S A i).map (e i : HcV D U σ i →ₗ[ℂ] HcV D U' σ i) =
        GeneralisedHeckeEigenspace₂ D U' σ S A i) ∧
      ∀ i t (φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)) (φ' : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ)),
        IsDoubleCosetHeckeOperator₃ D U σ t φ → IsDoubleCosetHeckeOperator₃ D U' σ (g * t * g⁻¹) φ' → ∀ x, e i (CohomologyEndomorphism₂ D U σ φ i x) = CohomologyEndomorphism₂ D U' σ φ' i (e i x)) ∧
    ∀ (w : RamanujanSelberg.Pl D.K) (σw : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N) (gw : GL (Fin D.N) (w.adicCompletion D.K)), comp D g w = gw.val →
      ∃ ew : Fix σw (Uw w) ≃ₗ[ℂ] Fix σw (Uw' w), ∀ (tw : GL (Fin D.N) (w.adicCompletion D.K))
        (Tw : Fix σw (Uw w) →ₗ[ℂ] Fix σw (Uw w)) (Tw' : Fix σw (Uw' w) →ₗ[ℂ] Fix σw (Uw' w)),
        IsLocalHeckeOperator σw (Uw w) tw Tw → IsLocalHeckeOperator σw (Uw' w) (gw * tw * gw⁻¹) Tw' → ∀ v, ew (Tw v) = Tw' (ew v)
def Core2Of3 : Prop := ModelExistsIntegralLevel → C2a → C2b → C3z → C4z → LevConjH → ArtinGalois.CuspidalOccurrence.OccurrenceForSatakeEquivalentForm
end ArtinGalois.HarmonicCochainModel
