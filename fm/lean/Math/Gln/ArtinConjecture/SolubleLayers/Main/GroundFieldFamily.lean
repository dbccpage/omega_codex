import Gln.ArtinConjecture.SolubleLayers.Main.Defs
namespace ArtinSoluble.Main
variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B}

theorem FamilyTheorems.exists_ground (h : FamilyTheorems) (hc : Δ.Large c) {F : DworkFamily.St.Fld} (hF : ArtinGalois.Data.Ground Δ.d9.F Δ.d10.Ω F) :
    ∃ G : Ground Δ c, G.D.F = F := by
  obtain ⟨h1, h2⟩ := h.f0_join B _ _ _ _ _ _ _ _ _ _ Δ.d11 Δ.base
  obtain ⟨D, e, hD⟩ := h1 F hF
  obtain ⟨A, hA, hΩ⟩ := h2 D hD
  have ⟨_, _, _, _, _, s0, ns, neat, _⟩ := hD
  obtain ⟨φ, hφ, -⟩ := h.f10_4 B D A 1 ns neat s0 .one
  have seed : ArtinGalois.Fam.Seed A c φ := ⟨⟨ns, neat⟩, s0, hc.ψ D A hD hA, hφ⟩
  obtain ⟨𝔊, h𝔊⟩ := h.complexes B D c seed.1
  obtain ⟨⟨f⟩, ha⟩ := (h.f10_1 B D A c φ seed).2 𝔊 h𝔊
  exact ⟨⟨D, hD, A, hA, hΩ, 𝔊, φ, seed, f, (ha f).2.1.some⟩, e⟩

end ArtinSoluble.Main
