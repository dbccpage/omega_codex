import Gln.Functoriality.Statements.ArchimedeanExactness.TransportStatement
import Gln.Functoriality.Statements.ArchimedeanExactness.WeakLifts
import Gln.Functoriality.Statements.ArchimedeanParameters.GaloisRepresentations
open NumberField Matrix Complex Filter
open scoped Quaternion
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWeilGroup
open ArchimedeanLanglandsParameter (W)
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealFunctoriality (realParameterOfSum coI)
open WeilDeligneDictionary (ForAllNumberFieldModels ForAllExtensionModels IsGaloisRepTransport)
namespace GaloisMatchingArchExactness
open GaloisRepInfinitePlaces WeilToGaloisMap
theorem rep_eq {F : Type} [Field F] {Γ : Type} [Monoid Γ] {N : ℕ} (d : Γ →* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
    (r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin N) ℂ) : (ArtinSatoTate.rep r).comp d = rp d r :=
  MonoidHom.ext fun x => LinearMap.ext fun z => rfl
end GaloisMatchingArchExactness
open GaloisRepInfinitePlaces WeilToGaloisMap GaloisMatchingArchExactness in
theorem exactGal (h : ArchimedeanWeilGroupFacts) (hm : FieldModelsExist) (hs : UnitarySumOnModel) (hg : TrG) (he : WeilDeligneDictionary.GalEx) (F : Type) [Field F] [NumberField F] :
    ArchimedeanLanglandsParameter.ExactGal F := by
  intro S N r hr hW θ d hd
  obtain ⟨k, nk, ⟨σ⟩⟩ := hm.1 F
  obtain ⟨A, hU, hSat, hRec⟩ := hs k F σ S
  obtain ⟨j, ρ, hG, -, ⟨E, nE, -, hE⟩, -⟩ := he k F σ N r hr
  have fl : SolubleTowers.HasFiniteLevel₅ ρ := ⟨E, inferInstance, fun g b => (hE g).1 b⟩
  have mt : SolubleTowers.MatchesAlmostEverywhere₂ A (WeilDeligneTheory.ch ρ) := hg k F σ N r j ρ A hG fl hU (by
    filter_upwards [hW, hSat] with v h1 h2 P g a b c using ((h2 _).1 (h1 P g a b c)).symm)
  have art := infAll.2.2.2 k N ρ A fl mt
  rw [hRec, rep_eq]
  refine ⟨fun hm' => ?_, fun hn => ?_⟩
  · obtain ⟨c, hc⟩ := conj_ex θ ((re_iff σ _).1 hm')
    obtain ⟨g, hg', hgc⟩ := conj_at σ j r ρ hG θ c hc
    obtain ⟨a, b, hab, htr, hre⟩ := art.1 ⟨_, hm'⟩ g hg'
    have e : realParameterOfSum A ⟨_, hm'⟩ = artinRealParameter₂ a b := hre
    have hart := h.w5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a b
    rw [e]
    refine cls0 θ d (fun x => hd x) r _ (fun x hx => ?_) fun x hx => ?_
    · rw [hart, if_pos hx, ← hab]; push_cast; rfl
    · rw [hart, if_neg fun e => WeilGroupStructure.not_both e hx, rel_uniq θ (fun y => hd x y) (rel_conj_of_inJ θ hx hc), ← hgc, htr]
  · rw [atEm_eq_replicate_zero_of_not_isReal (AdmissibleField.In.isobaricFamily A) _ N hn art.2]
    have hr' : ¬ IsRealEmbedding (θ.comp (algebraMap F _)) := fun e => hn ((re_iff σ _).2 e)
    refine cls0 θ d (fun x => hd x) r _ (fun x _ => (complexTrace_replicate_zero N _).symm) fun x hx => ?_
    exact (WeilGroupStructure.not_both (WeilGroupStructure.inC_of_not_isRealEmbedding hr' x) hx).elim
end ArchimedeanWeilGroup
end
