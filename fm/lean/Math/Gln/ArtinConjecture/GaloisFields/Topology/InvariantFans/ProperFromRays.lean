import Gln.ArtinConjecture.GaloisFields.Topology.InvariantFans.LevelSetStatements

set_option autoImplicit false

noncomputable section
open ArtinGalois.TFan

theorem ArtinGalois.TFanR.raysToOn_holds : ArtinGalois.TFanR.RaysToOn := by
  unfold ArtinGalois.TFanR.RaysToOn
  intro E _ _ Ω G _ act h
  refine ⟨h.1, fun K hK hKc => (h.2 K hK hKc).subset ?_⟩
  intro γ hγ
  obtain ⟨y, ⟨x, hx, hxy⟩, hy⟩ := hγ
  exact ⟨x, hx, y, hy, 1, one_pos, by rw [one_smul]; exact hxy⟩
