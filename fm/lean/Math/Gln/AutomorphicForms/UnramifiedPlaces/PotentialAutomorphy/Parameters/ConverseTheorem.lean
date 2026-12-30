import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Assembly.Statements
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SupercuspidalConverse.Main

theorem UnramifiedPlaces.PotentialAutomorphy.conv : UnramifiedPlaces.PotentialAutomorphy.Conv := by
  have := GeneralLinearForms.Main.Top.s_Ra_adelesLocallyCompact ℚ
  intro U n hn
  obtain ⟨m, lt, H⟩ := GeneralLinearForms.Converse.conv U n hn
  refine ⟨m, lt, fun h u w ne => (H h u w ne).imp fun S₀ K S le a off g => K S le a off fun θ hθ => ?_⟩
  exact (g θ hθ).mono fun k ⟨C, hC⟩ => ⟨C, fun f β fn e s b r => hC f β fn e ⟨s, b⟩ r⟩
