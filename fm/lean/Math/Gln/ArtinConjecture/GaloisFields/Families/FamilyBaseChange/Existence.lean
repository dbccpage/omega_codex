import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.FromRecognition
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F9_one
open ArtinGalois.Fam ArtinGalois.Fam.F9_one

set_option maxHeartbeats 800000 in
theorem baseChange_family_exists : PExist := by
  intro _ hUp hIns hS hFk hRec hTow hForm hT hLev hPow B D c 𝔊 φ0 𝓕 D' L hS0 hyp227 hGal' φ0' hBC 𝔊' h𝔊' 𝓕' hμ
  obtain ⟨nn, hnn, hle, hOKnn, hFormEv⟩ := hForm B D D' L hS0 𝓕.ok.1 hyp227
  obtain ⟨τ, τT, hτ, hlim, hev⟩ := hT B D (D'.lv nn hnn) c (lvL L nn hnn) hS0
  obtain ⟨𝔊'', h𝔊''⟩ := hUp.ex B (D'.lv nn hnn) c hOKnn
  obtain ⟨⟨𝓕'', hμ''⟩, hker⟩ := hLev B D' c 𝔊' φ0' 𝓕' nn hnn hle hOKnn 𝔊'' h𝔊''
  obtain ⟨fA, hfA, fT, hfT⟩ := stage_rec hUp hIns hS hFk hRec hTow 𝓕 L hGal' 𝓕' hBC hμ nn hnn hle
    (hFormEv.filter_mono le_sup_left) τ τT hτ hlim hev 𝓕'' hμ''
  exact stage_fin hUp hIns hS hFk hTow hPow 𝓕 L hGal' 𝓕' hBC hμ nn hnn hle (hFormEv.filter_mono le_sup_left)
    τ τT hτ hlim hev 𝓕'' hμ'' (hker 𝓕'' hμ'') fA hfA fT hfT

end ArtinGaloisProofs.F9_one
