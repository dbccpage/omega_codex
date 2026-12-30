import Gln.ArtinConjecture.GaloisFields.Families.ControlTheorem.NebentypusTrivialLevel
set_option autoImplicit false
open scoped Classical
noncomputable section
open ArtinGalois.Fam

set_option maxHeartbeats 800000 in
theorem ArtinGalois.Fam.hidaControlIntegralForm_holds : ArtinGalois.Fam.HidaControlIntegralForm := by
  unfold ArtinGalois.Fam.HidaControlIntegralForm
  intro B D c W0 C χ f0 πU hpt hfin _
  unfold LevelZeroPointHypotheses at hpt
  obtain ⟨_, _, _, _, hOK, _, _, _, hE, -⟩ := hpt
  obtain ⟨c0, hc⟩ := ArtinGaloisProofs.HidaControlLevel.eps_hom hfin hE
  refine ⟨c0, fun cc hcc o => ?_⟩
  obtain ⟨hcc1, hmul⟩ := hc cc hcc
  obtain ⟨U', Uw, hL, hle, h1⟩ := ArtinGaloisProofs.HidaControlLevel.level hOK.2 hfin hE hcc1 hmul
  exact ⟨basic D, WFb W0, DescendedBasicLattice c W0, invNebentypusAtWeightPoint f0, U', Uw,
    ⟨ArtinGaloisProofs.HidaControlLevel.descendedBasicLattice_full W0, ArtinGaloisProofs.HidaControlLevel.twistIsAction_invNebentypus W0 hcc1 hmul, hL, hle, h1⟩,
    o.T, o.hT, LinearMap.id, fun _ _ hx => hx, fun _ _ _ _ => rfl⟩
