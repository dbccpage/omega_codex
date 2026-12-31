import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.CharacterFromUnits.LocalComponents
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.CharacterFromUnits.Statements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
set_option autoImplicit false
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Topology WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A
set_option linter.unusedSectionVars false
noncomputable section

theorem ArtinGalois.Fam.GaloisReciprocityTransfer.galOfLoc_holds : ArtinGalois.Fam.GaloisReciprocityTransfer.GalOfLoc := by
  unfold ArtinGalois.Fam.GaloisReciprocityTransfer.GalOfLoc
  intro p _ k _ _ S χ hc hS hU
  have hU' : ArtinGaloisProofs.GaloisCharOfHecke.IsTrivialOnGlobalUnits S χ := hU
  obtain ⟨θ, hθ, he⟩ := ArtinGaloisProofs.GaloisCharOfHecke.gal_of_hecke' (fun s hs => ArtinGaloisProofs.GaloisCharOfHecke.padicInt_exists_open_subgroup_subset p hs) (ArtinGaloisProofs.GaloisCharOfHecke.mu hU')
    (ArtinGaloisProofs.GaloisCharOfHecke.mu_cont hU' hc) (ArtinGaloisProofs.GaloisCharOfHecke.mu_principal hU') (ArtinGaloisProofs.GaloisCharOfHecke.mu_inf hU')
  have loc : ∀ (w : HeightOneSpectrum (𝓞 k)) (P : Ideal Zb) (hP : P.IsMaximal) (hw : P.under (𝓞 k) = w.asIdeal)
      (g : G) (hW : g ∈ WeilDeligneTheory.WW k P) (hk : g ∈ Gal k) (b : (w.adicCompletionIntegers k)ˣ),
      (ArtinGaloisProofs.GaloisCharOfHecke.tK w b : w.adicCompletion k) =
        (weilReciprocityMap ⟨k, inferInstance, w, P, hP, hw⟩ ⟨g, hW⟩ : w.adicCompletion k) →
      θ ⟨g, hk⟩ = χ w b ^ (ClassFieldsTheory.H.ZZ k).index := fun w P hP hw g hW hk b hb => by
    have e := hecke_loc ClassFieldsTheory.classFieldTheory_of_reciprocity hθ w P hP hw ⟨g, hW⟩ ⟨g, hk⟩ _ rfl (localIdele_spec _ _)
    rw [he] at e
    rw [← e, show weilReciprocityMap ⟨k, inferInstance, w, P, hP, hw⟩ ⟨g, hW⟩ = ArtinGaloisProofs.GaloisCharOfHecke.tK w b from Units.ext hb.symm]
    exact ArtinGaloisProofs.GaloisCharOfHecke.mu_localUnit_eq_pow hU' hS w b
  refine ⟨(ClassFieldsTheory.H.ZZ k).index, θ, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, hθ,
    fun w P hP hw g hW hk b hb => loc w P hP hw g hW hk b hb, ?_⟩
  intro w hwS P hP hw h hI hk
  have hW : (h : G) ∈ WeilDeligneTheory.WW k P := LarsenPink.mem_WW_of_mem_inertia hP hI hk
  obtain ⟨w', e, hv⟩ := exists_valued_recL_eq_one_of_mem_inertia weil (rec' ClassFieldsTheory.classFieldTheory_of_reciprocity weil) ⟨k, inferInstance, w, P, hP, hw⟩ (g := h) ⟨hI, hk⟩
  have ew : (⟨h, hW⟩ : WeilDeligneTheory.WW k P) = w' := Subtype.ext e
  have := loc w P hP hw h hW hk (ArtinGaloisProofs.GaloisCharOfHecke.uo w ⟨_, ArtinGaloisProofs.GaloisCharOfHecke.mem_OU_of_valued_eq_one hv⟩) (by rw [ew]; rfl)
  exact this.trans (by rw [hS w hwS, MonoidHom.one_apply, one_pow])
