import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Disc.Cocycle

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc

open Disc

theorem smallDiscsExist_of (ι : ℂ ≃+* ℂ_[2]) (bounded : DerivativesAreBounded) : SmallDiscsExist ι := by
  intro K₀ n g Φ Z b l _ hS hF w hw
  have h := standing hS hF
  obtain ⟨r, D⟩ := exists_isRadius (ι := ι) bounded h hw
  have near := (eventually_norm_lt D.pos).and (eventually_mem.and (D.eventually_regular hS hF))
  exact {
    converges := ⟨r, D.pos, fun _ => D.reg h, D.per, D.jets⟩
    tendsto := fun _ => tendsto_regular_nearby hF hw
    onto := D.nhds_le_map hS hF
    labels := near.mono fun _ hv _ => D.sum_thetaJets_eq_up_to_labels_keeping_weilPairing hS hF hv.1 hv.2.1 hv.2.2
    carries := near.mono fun _ hv =>
      exists_carries hS hF hw hv.2.1 hv.1 (fun ν => D.cover hF (MumfordTateTateForms.LG.odd_level_pow h ν)) D.per hv.2.2
    cocycle := ⟨_, near, fun _ hv _ hv' _ _ _ _ => D.cocycle hS hF hv.1 hv'.1⟩ }

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc
