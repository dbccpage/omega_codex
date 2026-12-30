import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalParameters.UnitarySum
import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.SumOfCharacters
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open NumberField
noncomputable section

theorem ArtinGalois.SupportRestrictionCharacters.supportRestrictsAtFinitePlaces_holds : ArtinGalois.SupportRestrictionCharacters.SupportRestrictsAtFinitePlaces := by
  unfold ArtinGalois.SupportRestrictionCharacters.SupportRestrictsAtFinitePlaces
  intro k K _ _ _ _ h hk hK τ SK hτ hSK hAE a ε r hL
  intro u j hj m V hV
  letI := ArtinGalois.alg h
  obtain ⟨π, uπ, hl⟩ := ArtinGaloisProofs.ComponentParameter.links τ
  obtain ⟨ρ, uρ, hl'⟩ := ArtinGaloisProofs.ComponentParameter.links SK
  have uA := ArtinGaloisProofs.SplitPlaceBaseChange.unit_hat τ π uπ
  have uA' := ArtinGaloisProofs.SplitPlaceBaseChange.unit_hat SK ρ uρ
  have W := ArtinGaloisProofs.ComponentParameter.wbc h τ SK hτ hSK hAE π ρ hl hl'
  have e := ArtinGaloisProofs.ComponentParameter.restriction_of_weakBaseChange₂ h hk hK uA uA' W
  let φ : ∀ u : RamanujanSelberg.Pl k, WeilDeligneTheory.Par (WeilDeligneTheory.ptV k u) := fun u => LocalLanglandsCorrespondence.parI (WeilDeligneTheory.ptV k u) (ArtinGaloisProofs.SplitPlaceBaseChange.liftedIsobaricSum τ π)
  let φ' : ∀ u : RamanujanSelberg.Pl K, WeilDeligneTheory.Par (WeilDeligneTheory.ptV K u) := fun u => LocalLanglandsCorrespondence.parI (WeilDeligneTheory.ptV K u) (ArtinGaloisProofs.SplitPlaceBaseChange.liftedIsobaricSum SK ρ)
  have hfam : ∀ u u', AutomorphicRepresentationsGL.PlaceLiesOver₆ h u u' →
      φ' u' = AutomorphicRepresentationsGL.resP (WeilDeligneTheory.ptV k u) (WeilDeligneTheory.ptV K u') (WeilDeligneTheory.mv (WeilDeligneTheory.ptV k u) (WeilDeligneTheory.ptV K u')) (φ u) :=
    fun u u' ow => ArtinGaloisProofs.ComponentParameter.fam h uA uA' e u u' ow
  have hc : ∀ x : k, (RingEquiv.refl K) (AutomorphicRepresentationsGL.incl h x) = algebraMap k K ((RingEquiv.refl k) x) := fun _ => rfl
  have hV1 := ArtinGaloisProofs.ComponentParameter.finiteParameter_unitarySum hL τ hτ.1 π hl hV
  have ow : AutomorphicRepresentationsGL.PlaceLiesOver₆ h (AutomorphicRepresentationsGL.plE (RingEquiv.refl k) (u.under (𝓞 k))) (AutomorphicRepresentationsGL.plE (RingEquiv.refl K) u) := by
    rw [ArtinGaloisProofs.ComponentParameter.placeEquiv_refl, ArtinGaloisProofs.ComponentParameter.placeEquiv_refl]
    exact ArtinGaloisProofs.ComponentParameter.over_under h u
  have hdim : SymmetricPowerDeduction.Loc.parameterDim (φ' (AutomorphicRepresentationsGL.plE (RingEquiv.refl K) u)) = m := by
    rw [hfam _ _ ow, (WeilDeligneDictionary.gDim.2.2 k K k K h (RingEquiv.refl k) (RingEquiv.refl K) hc).2 _ _ _ ow]
    exact ArtinGaloisProofs.ComponentParameter.dim_eq_of_finiteParameter hV1
  obtain ⟨V', hV'⟩ := (ArtinGaloisProofs.InducedSatakeParameters.gex K K (RingEquiv.refl K) u m).1 _ hdim
  have hres : LocalCorrespondence.WD.IsRes j V V' :=
    ArtinGaloisProofs.InducedSatakeParameters.satake_restriction_holds k K k K h (RingEquiv.refl k) (RingEquiv.refl K) hc φ φ' hfam (u.under (𝓞 k)) u j m V V'
      hj hV1 hV'
  choose σ' hσ' using fun i => ArtinGaloisProofs.LocalComponentExistence₂.loc_ex (SK.f i) (hSK.2 i) u
  have hx : ∀ i, SK.x i = 0 := hSK.1
  have hsum : WeilDeligneDictionary.FinPar (RingEquiv.refl K) u V'
      (∑ i, SymmetricPowerDeduction.Loc.shift (SK.x i) (AutomorphicRepresentationsGL.Cusp.par (WeilDeligneDictionary.ptOf (RingEquiv.refl K) u) (ρ i))) := by
    simp only [hx, SymmetricPowerDeduction.Loc.shift_zero]
    have e2 := ArtinGaloisProofs.SplitPlaceBaseChange.parameter_liftedIsobaricSum SK ρ (AutomorphicRepresentationsGL.plE (RingEquiv.refl K) u)
    rw [← e2]
    exact hV'
  have hIS := ((ArtinGaloisProofs.InducedSatakeParameters.globalLocalStatement_holds K K (RingEquiv.refl K) u).1 (Fin SK.r) (fun i => (SK.f i).n)
    (fun i => r _ _ (σ' i)) SK.x (fun i => AutomorphicRepresentationsGL.Cusp.par (WeilDeligneDictionary.ptOf (RingEquiv.refl K) u) (ρ i)) m V'
    (fun i => ArtinGaloisProofs.ComponentParameter.finiteParameter_of_component hL (σ' i) (ρ i) (ArtinGaloisProofs.ComponentParameter.rIso_loc_of_link (SK.f i).pos (hσ' i) (ρ i) (hl' i)))).1 hsum
  obtain ⟨X, -, hX⟩ := hres
  exact ⟨V', ⟨X, hX⟩, fun i => r _ _ (σ' i), fun i => ⟨σ' i, hσ' i, ⟨1, by simp, fun w => by simp⟩⟩, hIS⟩
