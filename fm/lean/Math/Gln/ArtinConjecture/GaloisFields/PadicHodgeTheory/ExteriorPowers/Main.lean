import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.ExteriorPowers.UnramifiedQuotientBound
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.ExteriorPowers.WeilDeligne
set_option autoImplicit false
open Matrix PadicHodge Finset

theorem ArtinGalois.AutomorphyLiftingGlobalData.exteriorTwistWeilDeligne_holds : ArtinGalois.AutomorphyLiftingGlobalData.ExteriorTwistWeilDeligne := by
  intro p b κ i _ H U hκ hi0 hi hc hht
  have hcW : Crys H (ArtinGalois.Data.TwistedExteriorPower κ i U) := ArtinGaloisProofs.ExteriorTwistWeilDeligneProof.crystalline_twistedExteriorPower κ i hc
  refine ⟨hcW, fun γ => ArtinGaloisProofs.ExteriorTwistWeilDeligneProof.hodgeTate_weights_twistedExteriorPower b κ i U hκ hi hc hht γ, ?_, fun r hr => ?_⟩
  · obtain ⟨M, hM, -, h0⟩ := ArtinGaloisProofs.ExteriorTwistWeilDeligneProof.hodgeTate_weights_twistedExteriorPower b κ i U hκ hi hc hht 1
    have hL : IsHodgeTateLocal H (ArtinGalois.Data.TwistedExteriorPower κ i U) := (local_admissibility_laws p).hodgeTateOfDeRham _ _ _ ((local_admissibility_laws p).cris_dR _ _ _ hcW)
    obtain ⟨w, hw, hb⟩ := W.exists_hodgeTateBasis_of_isHodgeTateLocal hL hM
    refine ArtinGaloisProofs.ExteriorTwistWeilDeligneProof.unr_le _ hcW.1 1 w hb ?_
    rw [← hw, Multiset.count_map] at h0
    exact le_of_eq ((congrArg Multiset.card (Multiset.filter_congr fun k _ => eq_comm)).trans h0)
  · refine ⟨_, PhiModuleTheory.G.wdTwist p _ H (ArtinGaloisProofs.ExteriorTwistWeilDeligneProof.ExteriorPowerRep i U) (ArtinGalois.Data.TwistedExteriorPower κ i U) _ _ 0 (ArtinGaloisProofs.ExteriorTwistWeilDeligneProof.Wi_val_eq_smul_of_mem κ i U H)
      (ArtinGaloisProofs.ExteriorTwistWeilDeligneProof.isWeilDeligne_exteriorPowerRep i hr), fun γ _ f hd => ?_⟩
    have e : ((κ * i * (2 * b + 1 - i) / 2 : ℕ) : ℤ) * (f : ℤ) = ((f * (κ * i * (2 * b + 1 - i) / 2) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, mul_comm]
    rw [PhiModuleTheory.G.WeilGroupDegree.weilDegree_eq_sub hd, Nat.cast_zero, zero_sub, mul_neg, _root_.zpow_neg, e, zpow_natCast]
