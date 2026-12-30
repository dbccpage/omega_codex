import Gln.ArtinConjecture.GaloisFields.Families.GenericTrace.TraceStatements
import Gln.ArtinConjecture.GaloisFields.Families.TraceLimitMap.ClassicalPoints
set_option autoImplicit false
open Filter
noncomputable section
namespace ArtinGalois.Fam.F8_trace
open ArtinGalois.Fam
set_option maxHeartbeats 800000

theorem n_join_holds : N_join := by
  intro h1 h2 h3 _ hUp hO hS hF h0 B D c 𝔊 φ0 𝓕 m hm U hU
  obtain ⟨Λ, hΛ, hA⟩ := h1 hO hS h0 B D c
  have hcl := h3 hUp hO hS hF h0 B D c 𝔊 φ0 𝓕 Λ hΛ (hA _ _ _) m hm U hU
  obtain ⟨u, v, hv, hov, hreg⟩ := h2 hUp hO hS hF h0 B D c 𝔊 φ0 𝓕 Λ hΛ (hA _ _ _) m hm U hU
    (fun χ x X h e => (hcl χ x X h e).1)
  refine ⟨u, v, hv, hov, fun χ x Fs X hAp hE => ?_⟩
  obtain ⟨s, t, hs, hst, hw⟩ := hreg χ x X hAp.1 hE
  refine ⟨s, t, hs, hst, fun z hz => ?_⟩
  obtain ⟨w, hlim, hact⟩ := (hcl χ x X hAp.1 hE).2 Fs z hAp hz
  rw [hw w hact, mul_div_assoc, div_self hs, mul_one]
  exact hlim

theorem existsLimitMapExtension_holds : ExistsLimitMapExtension := by
  intro _ _ hS h0 B D c
  obtain ⟨m, ⟨e⟩⟩ := (hS B D c).1
  exact ⟨ArtinGaloisProofs.F8_trace.Lam D c e, ⟨ArtinGaloisProofs.F8_trace.Lam_null D c e, ArtinGaloisProofs.F8_trace.Lam_lim D c e⟩,
    fun _ _ 𝓕 => ArtinGaloisProofs.F8_trace.lam_at D c e hS h0 𝓕⟩

end ArtinGalois.Fam.F8_trace
