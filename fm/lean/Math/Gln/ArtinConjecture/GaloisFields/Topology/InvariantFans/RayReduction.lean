import Gln.ArtinConjecture.GaloisFields.Topology.InvariantFans.LevelSetStatements

set_option autoImplicit false

noncomputable section
open ArtinGalois.TFan ArtinGalois.TFanR

theorem ArtinGalois.TFanR.pFanRaysJ_holds : ArtinGalois.TFanR.PFanRaysJ := by
  unfold ArtinGalois.TFanR.PFanRaysJ
  intro hD hU hR hB hG hS
  intro E _ _ _ Ω G _ act hΩ hP
  obtain ⟨act', c, hc, hact', hdet, hP'⟩ := hD E Ω G act hΩ hP
  obtain ⟨P, hPF, hPI⟩ := hU E Ω G act' hΩ hP' hdet
  obtain ⟨F, hF, hFI, -⟩ := hB E Ω G act' P hΩ (hR E Ω G act' hP') hPF hPI
  obtain ⟨F', hF', hFI', -⟩ := hG E Ω G act act' c hc hact' hΩ hP F hF hFI
  exact hS E Ω G act F' hΩ hF' hFI'
