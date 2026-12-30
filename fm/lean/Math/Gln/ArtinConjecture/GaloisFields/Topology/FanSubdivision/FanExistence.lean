import Gln.ArtinConjecture.GaloisFields.Topology.InvariantFans.PolyhedralFanStatements

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.FanProperOfRays
open ArtinGalois.TFan

theorem proper_of_rays {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : Type} [Group G]
    {act : G →* (E ≃L[ℝ] E)} {Ω : Set E} (h : ProperOnRays act Ω) : ProperOn act Ω := by
  refine ⟨h.1, fun K hK hc => (h.2 K hK hc).subset ?_⟩
  rintro γ ⟨y, ⟨x, hx, rfl⟩, hy⟩
  exact ⟨x, hx, act γ x, hy, 1, one_pos, (one_smul ℝ _).symm⟩

end ArtinGaloisProofs.FanProperOfRays

namespace ArtinGalois.TFan

theorem fanJoinP_holds : ArtinGalois.TFan.FanJoinP := by
  unfold ArtinGalois.TFan.FanJoinP
  intro hK hB hR E _ _ _ Ω G _ act 𝒱 hΩ hP hV
  have hP' := ArtinGaloisProofs.FanProperOfRays.proper_of_rays hP
  obtain ⟨P, hPF, hPI⟩ := hK E Ω G act hΩ hP
  obtain ⟨F, hF, hFI, -⟩ := hB E Ω G act P hΩ hP' hPF hPI
  obtain ⟨F', hF', hFI', hS, -⟩ := hR E Ω G act F 𝒱 hΩ hP' hF hFI hV
  exact ⟨F', hF', hFI', hS⟩

end ArtinGalois.TFan
