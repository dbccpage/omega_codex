import Gln.Functoriality.Bridges.Part02
open NumberField Matrix
set_option linter.unusedVariables false
namespace FunctorialityAllFields
open AutomorphicRepresentation (Fam Rep)
theorem artinL_of (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) {a ε rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (F : Type) [Field F] [NumberField F]
    {H : ∀ N, (Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) → Prop} (b5 : AutomorphicRepresentation.StrongArtin F rec H)
    (N : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) (φ : Fam F N) (hc : Continuous ρ) (h1 : ρ ≠ 1)
    (hirr : ∀ W : Submodule ℂ (Fin N → ℂ), (∀ σ, ∀ y ∈ W, (ρ σ).val.mulVec y ∈ W) → W = ⊥ ∨ W = ⊤) (hH : H N ρ)
    (hφ : φ.Gal ρ) : CompletedLFunctionResults.Nice ε φ 0 := by
  have sl : AutomorphicRepresentation.SatLink := AutomorphicRepComparison.tLa (WeilDeligneDictionary.checksS (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG))
  obtain ⟨π, φ₁, cu, un, hr, hG₁⟩ := b5 N ρ hc (CompletedLFunctionTheory.GaloisFamilyUniqueness₂.pos ρ h1) hirr hH
  obtain ⟨T, hN, hT⟩ := ((CompletedLFunctionResults.h1G hG a ε rec hL F).2.1 N 1 (fun _ => N) (fun _ => π) φ one_pos
    (CompletedLFunctionTheory.GaloisFamilyUniqueness₂.isobaric_singleton_of_cuspidal cu un hr (CompletedLFunctionTheory.galoisFamilyUniqueness_holds F N ρ φ₁ φ hG₁ hφ))).1
  have e : T = 0 := Multiset.eq_zero_of_forall_notMem fun t ht => by
    have hc' := hT t
    have : {i : Fin 1 | CompletedLFunctionResults.IsAbs π t} = ∅ := Set.eq_empty_of_forall_notMem fun _ hi =>
      h1 (CompletedLFunctionTheory.galAbs sl a ε rec hL F N ρ π φ₁ t hc hr hG₁ hi)
    rw [this, Set.ncard_empty] at hc'
    exact (Multiset.count_eq_zero.1 hc') ht
  exact e ▸ hN
end FunctorialityAllFields
