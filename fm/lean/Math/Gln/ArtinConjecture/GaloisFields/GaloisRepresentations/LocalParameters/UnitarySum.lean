import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalParameters.ComponentParameter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryDescent.LocalComponents
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.Existence02
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.BaseChangeInduction
import Gln.Functoriality.SmallRank.EllipticCurves.HasseWeilCM.ParameterBaseChange
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.ComponentParameter

section
variable {k : DworkFamily.St.Fld} [NumberField k]

theorem rIso_loc_of_link {v : RamanujanSelberg.Pl k} {n : ℕ} (hn : 0 < n) {φ : RamanujanSelberg.G k n → ℂ} {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n}
    (h : ArtinGalois.Aut.Loc v φ σ) (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) (hl : RamanujanSelberg.Link φ π) : AutomorphicRepresentationsGL.IsIsomorphicRep (RegularReciprocity.WeilDeligneComparison₂.underlyingRep₂ σ) (π.loc v) :=
  RegularReciprocity.WeilDeligneComparison₂.loc_link RamanujanSelberg.down RamanujanSelberg.satakeLocalComponentProperties_holds RamanujanSelberg.hkL RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.strongMultiplicityOneSatake_holds hn h.1 h.2 π hl

theorem finiteParameter_of_formParameter {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {v : RamanujanSelberg.Pl k} {f : RamanujanSelberg.Form k}
    (π : AutomorphicRepresentationsGL.Cusp k (Fin f.n)) (hl : RamanujanSelberg.Link f.φ π) {U : LocalCorrespondence.WD (LocalCorrespondence.lf v) f.n} (hU : ArtinGalois.Aut.HasFiniteLocalParameter r v f.φ U) :
    WeilDeligneDictionary.FinPar (RingEquiv.refl k) v U (AutomorphicRepresentationsGL.Cusp.par (WeilDeligneDictionary.ptOf (RingEquiv.refl k) v) π) := by
  obtain ⟨σ, hσ, hiso⟩ := hU
  exact finiteParameter_of_iso (finiteParameter_of_component hL σ π (rIso_loc_of_link f.pos hσ π hl)) hiso

theorem finiteParameter_unitarySum {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {v : RamanujanSelberg.Pl k} (S : RamanujanSelberg.RealIsobaricSum k)
    (hS : S.Unitary) (π : ∀ i, AutomorphicRepresentationsGL.Cusp k (Fin (S.f i).n)) (hl : ∀ i, RamanujanSelberg.Link (S.f i).φ (π i)) {m : ℕ}
    {V : LocalCorrespondence.WD (LocalCorrespondence.lf v) m} (hV : ArtinGalois.Aut.IsobaricHasFiniteParameter r v S V) :
    WeilDeligneDictionary.FinPar (RingEquiv.refl k) v V
      (LocalLanglandsCorrespondence.parI (WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE (RingEquiv.refl k) v)) (ArtinGaloisProofs.SplitPlaceBaseChange.liftedIsobaricSum S π)) := by
  obtain ⟨U, hU, hs⟩ := hV
  have H := ((ArtinGaloisProofs.InducedSatakeParameters.globalLocalStatement_holds k k (RingEquiv.refl k) v).1 (Fin S.r) (fun i => (S.f i).n) U S.x
    (fun i => AutomorphicRepresentationsGL.Cusp.par (WeilDeligneDictionary.ptOf (RingEquiv.refl k) v) (π i)) m V
    (fun i => finiteParameter_of_formParameter hL (π i) (hl i) (hU i))).2 hs
  have hx : ∀ i, S.x i = 0 := hS
  rw [ArtinGaloisProofs.SplitPlaceBaseChange.parameter_liftedIsobaricSum]
  simpa only [hx, SymmetricPowerDeduction.Loc.shift_zero] using H

theorem links (S : RamanujanSelberg.RealIsobaricSum k) :
    ∃ π : ∀ i, AutomorphicRepresentationsGL.Cusp k (Fin (S.f i).n), (∀ i, (π i).Unitary) ∧ ∀ i, RamanujanSelberg.Link (S.f i).φ (π i) := by
  choose π hu hl using fun i => RamanujanSelberg.down k (S.f i)
  exact ⟨π, hu, hl⟩

theorem sat_ev (S : RamanujanSelberg.RealIsobaricSum k) (hS : ArtinGalois.Pair.IsSum S) (π : ∀ i, AutomorphicRepresentationsGL.Cusp k (Fin (S.f i).n))
    (hl : ∀ i, RamanujanSelberg.Link (S.f i).φ (π i)) :
    ∀ᶠ v in Filter.cofinite, ∀ i, ((π i).loc (AutomorphicRepresentationsGL.plE (RingEquiv.refl k) v)).Sph ∧
      AutomorphicTensorProduct.sat ((π i).loc (AutomorphicRepresentationsGL.plE (RingEquiv.refl k) v)) = ArtinGalois.Pair.sat (S.f i).φ v := by
  have H : ∀ᶠ v in Filter.cofinite, ∀ i, ∃ a, RamanujanSelberg.Sat v (S.f i).φ a := Filter.eventually_all.2 fun i => hS.2 i
  filter_upwards [H] with v hv i
  obtain ⟨a, ha⟩ := hv i
  rw [placeEquiv_refl v]
  have e := ArtinGaloisProofs.UnitaryDescentSetup.pi_sat (S.f i) (hS.2 i) (π i) (hl i) v a
    ⟨(S.f i).φ, Submodule.subset_span ⟨hS.2 i, (S.f i).cusp, Filter.Eventually.of_forall fun _ _ h => h⟩,
      (S.f i).cusp.ne, ha⟩
  exact ⟨e.1, e.2.trans (ArtinGaloisProofs.WeakTransferDataEquality.sat_unique (S.f i).cusp.ne ha (ArtinGaloisProofs.WeakTransferDataEquality.sat_spec ⟨a, ha⟩))⟩
end

section
variable {k K : DworkFamily.St.Fld} [NumberField k] [NumberField K]

theorem wbc (h : k ≤ K) (τ : RamanujanSelberg.RealIsobaricSum k) (SK : RamanujanSelberg.RealIsobaricSum K) (hτ : ArtinGalois.Pair.IsSum τ) (hK : ArtinGalois.Pair.IsSum SK)
    (hAE : letI := ArtinGalois.alg h; ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.isobaricSumDatum SK) (ArtinGalois.Pair.res K (ArtinGalois.Pair.isobaricSumDatum τ)))
    (π : ∀ i, AutomorphicRepresentationsGL.Cusp k (Fin (τ.f i).n)) (ρ : ∀ j, AutomorphicRepresentationsGL.Cusp K (Fin (SK.f j).n))
    (hl : ∀ i, RamanujanSelberg.Link (τ.f i).φ (π i)) (hl' : ∀ j, RamanujanSelberg.Link (SK.f j).φ (ρ j)) :
    AutomorphicTensorProduct.WBC h (ArtinGaloisProofs.SplitPlaceBaseChange.liftedIsobaricSum τ π) (ArtinGaloisProofs.SplitPlaceBaseChange.liftedIsobaricSum SK ρ) := by
  letI := ArtinGalois.alg h
  exact ArtinGaloisProofs.SplitPlaceBaseChange.weakBaseChange_of_data_eq BaseChangeAndInduction.Main.glob h (RingEquiv.refl k) (RingEquiv.refl K) (fun _ => rfl)
    (fun w => ⟨(AutomorphicTensorProduct.placeBelow_eq_iff₃ h w _).2 rfl, BaseChangeAndInduction.Q.fd_eq h w⟩) τ SK hτ hK hAE π ρ (sat_ev τ hτ π hl)
    (sat_ev SK hK ρ hl')

theorem restriction_of_weakBaseChange₂ [IsCMField k] [IsCMField K] (h : k ≤ K) (hk : AutomorphicTensorProduct.Base k) (hK : AutomorphicTensorProduct.Base K) {A : AutomorphicTensorProduct.Isob k}
    {A' : AutomorphicTensorProduct.Isob K} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (W : AutomorphicTensorProduct.WBC h A A') : TotallyRealFunctoriality.IsWeilRestriction A A' :=
  ((LocalLanglandsCorrespondence.LocalLanglandsMain.c16 LocalLanglandsCorrespondence.Top.coh).2.1 k hk K h A A' hK uA uA').1 W

theorem fam (h : k ≤ K) {A : AutomorphicTensorProduct.Isob k} {A' : AutomorphicTensorProduct.Isob K} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (e : TotallyRealFunctoriality.IsWeilRestriction A A')
    (u : AutomorphicTensorProduct.Pl k) (u' : AutomorphicTensorProduct.Pl K) (ow : AutomorphicRepresentationsGL.PlaceLiesOver₆ h u u') :
    LocalLanglandsCorrespondence.parI (WeilDeligneTheory.ptV K u') A' =
      AutomorphicRepresentationsGL.resP (WeilDeligneTheory.ptV k u) (WeilDeligneTheory.ptV K u') (WeilDeligneTheory.mv (WeilDeligneTheory.ptV k u) (WeilDeligneTheory.ptV K u')) (LocalLanglandsCorrespondence.parI (WeilDeligneTheory.ptV k u) A) :=
  TotallyRealFunctoriality.x2.par_res LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
    (LocalLanglandsCorrespondence.fin3 (AutomorphicTensorProduct.TensorProductFromCohomology.core_of_hasCoh LocalLanglandsCorrespondence.Top.coh) BaseChangeAndInduction.Main.archimedeanBaseChange_holds (AutomorphicTensorProduct.TensorProductFromCohomology.galois_representation_property_of LocalLanglandsCorrespondence.Top.coh)).2.2.2.2.2.2.2.2.2.2.2.1
    (TotallyRealFunctoriality.smf (AutomorphicTensorProduct.TensorProductFromCohomology.tensorProduct_hypotheses_of LocalLanglandsCorrespondence.Top.coh))
    (LocalLanglandsCorrespondence.fin3 (AutomorphicTensorProduct.TensorProductFromCohomology.core_of_hasCoh LocalLanglandsCorrespondence.Top.coh) BaseChangeAndInduction.Main.archimedeanBaseChange_holds (AutomorphicTensorProduct.TensorProductFromCohomology.galois_representation_property_of LocalLanglandsCorrespondence.Top.coh)).2.2.2.2.2.2.2.2.2.2.1
    h A A' uA uA' e ow

theorem over_under (h : k ≤ K) (u : RamanujanSelberg.Pl K) :
    AutomorphicRepresentationsGL.PlaceLiesOver₆ h (letI := ArtinGalois.alg h; u.under (𝓞 k)) u := rfl
end

end ArtinGaloisProofs.ComponentParameter
