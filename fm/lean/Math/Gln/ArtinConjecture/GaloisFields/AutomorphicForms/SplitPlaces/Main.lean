import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SplitPlaces.WeakBaseChange
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SplitPlaces.LocalRestriction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SplitPlaces.DegreeOne
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.ExactLiftsOfSums
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.SplitPlaceBaseChange
open ArtinGalois.Par ArtinGalois.Pair ArtinGalois.Aut

theorem main (L2 : ArtinGalois.LocalGlobalInputs.Lent2) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (hTC : IsTotallyComplex F)
    (hGal : IsGalois F K) (hp : (Module.finrank F K).Prime) (A : RamanujanSelberg.RealIsobaricSum F) (A' : RamanujanSelberg.RealIsobaricSum K) (φ : Fam F)
    (θ X : Fam K) (hA : IsSum A) (hA' : IsSum A') (hAE : EqAtAlmostAllPlaces (isobaricSumDatum A') (res K (isobaricSumDatum A))) (hφ : OfSum r A φ)
    (hRes : ArtinGalois.Par.Res φ θ) (hX : OfSum r A' X) :
    InfEq X θ ∧ ∀ w : RamanujanSelberg.Pl K, w.asIdeal.ramificationIdx (𝓞 F) = 1 → w.asIdeal.inertiaDeg (𝓞 F) = 1 →
      (X.fin w).tr = (θ.fin w).tr := by
  have := hTC
  obtain ⟨k0, k1, _, _, _, s, σ, -, hinc, hc, -, -, -, hCy⟩ := SolubleTowers.modelsInAlgClosure_of_towers SolubleTowers.twF F K
  obtain ⟨t, τ, η, C⟩ := hCy hGal hp
  have P := SolubleTowers.plD L2.inn k0 k1 C.le hinc
  have hc' : ∀ x, σ (AutomorphicRepresentationsGL.incl C.le x) = algebraMap F K (s x) := fun x => by rw [P.2.1]; exact hc x
  have tcF : ∀ ψ : F →+* ℂ, ¬ ComplexEmbedding.IsReal ψ := not_isReal_of_isTotallyComplex
  have tck0 : ∀ ψ : k0 →+* ℂ, ¬ ComplexEmbedding.IsReal ψ := fun ψ h =>
    tcF (ψ.comp s.symm.toRingHom) (h.comp _)
  have : IsTotallyComplex k0 := isTotallyComplex_of_not_isReal tck0
  have tcK : ∀ ψ : K →+* ℂ, ¬ ComplexEmbedding.IsReal ψ := not_isReal_of_ringHom (algebraMap F K) tcF
  have : IsTotallyComplex K := isTotallyComplex_of_not_isReal tcK
  have : IsTotallyComplex k1 := isTotallyComplex_of_not_isReal fun ψ h => tcK (ψ.comp σ.symm.toRingHom) (h.comp _)
  obtain ⟨π', uπ, finπ, coπ, satπ⟩ := lift_sum L2 hL k0 s A hA φ hφ
  obtain ⟨ρ', uρ, finρ, coρ, satρ⟩ := lift_sum L2 hL k1 σ A' hA' X hX
  have uA := unit_hat A π' uπ
  have uB := unit_hat A' ρ' uρ
  have W := weakBaseChange_of_data_eq L2.inn.glob C.le s σ hc (fun w => P.1 w) A A' hA hA' hAE π' ρ' satπ satρ
  have EX : BaseChangeAndInduction.IsExactAtSplitPlaces C.le (liftedIsobaricSum A π') (liftedIsobaricSum A' ρ') := BaseChangeAndInduction.TwistActionPoleCount.exactBaseChange_of_weakBaseChange L2.inn.smo C
    (BaseChangeAndInduction.TwistActionPoleCount.hasBaseChange_of_unitary_of_cusp L2.inn.wops C.le fun b ub => (L2.ac k0 k1 _ t τ η C hp tck0).2.1 b ub) uA uB W
  obtain ⟨hn, hres, -, -, hco⟩ := hRes
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · funext w hw
    exact absurd hw (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w))
  · funext w hw
    have hv : (w.comap (algebraMap F K)).IsComplex := IsTotallyComplex.isComplex _
    rw [coρ w hw, hco w hw hv, coπ _ hv, pE_base_change L2.pq C hp _ _ uA uB W]
    have e1 : (w.embedding.comp σ.toRingHom).comp (AutomorphicRepresentationsGL.incl C.le) =
        (w.embedding.comp (algebraMap F K)).comp s.toRingHom := by
      ext x; simp [hc']
    rw [e1]
    have hm : w.comap (algebraMap F K) = InfinitePlace.mk (w.embedding.comp (algebraMap F K)) := by
      rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
    unfold ArtinGalois.Aut.orient
    rw [hm]
    split_ifs with h
    · rw [← h]
    · rcases InfinitePlace.embedding_mk_eq (w.embedding.comp (algebraMap F K)) with e | e
      · exact absurd e.symm h
      · rw [e, ComplexEmbedding.conjugate_comp, BaseChangeAndInduction.Ar.isobaricEmbeddingParam_conjugate]
        exact (BaseChangeAndInduction.Ar.negMultiset_negMultiset _).symm
  · intro w he hf
    obtain ⟨hsp, hund⟩ := split_of L2.inn C hp hinc s σ hc w he hf
    obtain ⟨e0, he0⟩ := (L2.auxiliaryHypotheses₃.df.ext F K).1 w
    have hR := hres w e0 he0
    have hV := (finite_parameter_cast s (w.under (𝓞 F)) hn (φ.fin (w.under (𝓞 F))) _).2 (finπ (w.under (𝓞 F)))
    obtain ⟨hov, hθ⟩ := finite_parameter_restrict C.le s σ hc' (w.under (𝓞 F)) w e0 he0 _ _ _ hV hR
    have hsplE := BaseChangeAndInduction.exists_isSplitCompletionIso_of_splitIn AutomorphicTensorProduct.places C hp hund hsp
    have exX : LocalLanglandsCorrespondence.ExX := (LocalLanglandsCorrespondence.fin3 (ClosedImplications.SO.M.O ModusPonensForm.ga1).core BaseChangeAndInduction.Main.archimedeanBaseChange_holds (ClosedImplications.SO.M.O ModusPonensForm.ga1).gal).2.2.2.1
    have hexx := exX k0 k1 C.le (liftedIsobaricSum A π') (liftedIsobaricSum A' ρ') _ _ uA uB EX hov hsplE
    have e : LocalLanglandsCorrespondence.parI (WeilDeligneTheory.ptV k1 (AutomorphicRepresentationsGL.plE σ w)) (liftedIsobaricSum A' ρ') = AutomorphicRepresentationsGL.resP (WeilDeligneDictionary.ptOf s (w.under (𝓞 F))) (WeilDeligneDictionary.ptOf σ w)
        (WeilDeligneTheory.mv (WeilDeligneDictionary.ptOf s (w.under (𝓞 F))) (WeilDeligneDictionary.ptOf σ w)) (LocalLanglandsCorrespondence.parI (WeilDeligneTheory.ptV k0 (AutomorphicRepresentationsGL.plE s (w.under (𝓞 F)))) (liftedIsobaricSum A π')) :=
      hexx
    rw [← e] at hθ
    exact tr_of_par σ w (X.fin w) (θ.fin w) _ (finρ w) hθ

end ArtinGaloisProofs.SplitPlaceBaseChange

theorem ArtinGalois.ComparisonReductions.nSplitEx_holds : ArtinGalois.ComparisonReductions.NSplitEx := by
  unfold ArtinGalois.ComparisonReductions.NSplitEx ArtinGalois.LocalConstantInductionReductions.NSplitEx ArtinGalois.LocalGlobalCompatibilityInputs.SplitEx
  intro L2 _ _ _ a ε r hL F K _ _ _ _ _ hTC hGal hp A A' φ θ X hA hA' hAE hφ hRes hX
  exact ArtinGaloisProofs.SplitPlaceBaseChange.main L2 hL hTC hGal hp A A' φ θ X hA hA' hAE hφ hRes hX
