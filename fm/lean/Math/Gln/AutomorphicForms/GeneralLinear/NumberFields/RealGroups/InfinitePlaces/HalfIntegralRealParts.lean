import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.InfinitePlaces.HarishChandraBoundSteps

open NumberField Filter RamanujanSelberg

namespace GeneralLinearForms.Link.A
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top

theorem transferAtInfinityRational_holds₂ : InfinitePlaceStep := by
  intro k _ _ hB f hf τ
  have := s_Ra_adelesLocallyCompact k
  have hE : Eigen f := hf.mono fun v ⟨a, ha, _⟩ => ⟨a, ha⟩
  rcases (s_CayleyRelation_St_exE k τ).2.2 with ⟨⟨e⟩⟩ | ⟨e, e1, e2⟩
  · obtain ⟨P, p1, p2, -⟩ := (s_PoincareParseval_St_pcI k _ τ rfl).1 e
    obtain ⟨v, l, ⟨h, h1, -⟩, h2⟩ := s_GlobalArchimedeanVectors_St_vec k ℝ P f p1 hE
    exact ⟨_, l, h1, (p2 _ _ _).2 h2, (hB ⟨f.n, f.pos, v, h⟩).2.2 τ l ((p2 _ _ _).2 h2)⟩
  · obtain ⟨P, p1, p2, -⟩ := (s_PoincareParseval_St_pcI k _ τ rfl).2 e e1 e2
    obtain ⟨v, l, ⟨h, h1, -⟩, h2⟩ := s_GlobalArchimedeanVectors_St_vec k ℂ P f p1 hE
    exact ⟨_, l, h1, (p2 _ _ _).2 h2, (hB ⟨f.n, f.pos, v, h⟩).2.2 τ l ((p2 _ _ _).2 h2)⟩

end GeneralLinearForms.Link.A
