import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalLayerStatements

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower.J
theorem chx_of_gen_deep_chx_rad_dc0_dc2_dc6 (gen : DualisingSheafSections) (dp : DeepLayerStatement) (ch : ChowFormExists₂) (rad : ChowFormNoRadical) (d0 : NodalLayerExists) (d2 : NodalLayerDegrees) (d6 : NodalLayerChowForm) : SurfaceActionLimitTower.J.LayerChowDataExists := by
  intro p _ _ Q G _ _ _ _ _ _ _ g h r x hp hl S
  obtain ⟨L⟩ := d0 p Q G g h r x hp hl S
  obtain ⟨⟨cn, ss, eu, -⟩, -, dg⟩ := d2 p Q G g h r x hp hl S L
  obtain ⟨a, b⟩ := d6 p Q G g h r x hp hl S L
  have cq := (dp (Qb p) p L.X G L.A cn (eu ▸ hl.2.2.2.2)).1
  have h2 : 2 ≤ h := by have := hl.2.2.2.2.2.2.2.2.1; omega
  refine ⟨?_, fun ω' ρ F c => ?_⟩
  · obtain ⟨ω, w⟩ := ((gen (Qb p) L.X).2.2.2.2 cn h).1 eu
    obtain ⟨F, c⟩ := ch (Qb p) L.X h ω cn cq h2 w ss
    obtain ⟨ρ, z⟩ := a ω F w c
    exact ⟨_, ρ, F, z⟩
  · obtain ⟨ω, -, w, c⟩ := b ω' ρ F c
    refine rad (Qb p) L.X h ω cn cq h2 w (fun v => ?_) F c
    obtain ⟨f, v, rfl⟩ := L.sur v
    rw [dg]
    have := S.stb v
    exact mul_pos (Int.natCast_pos.2 ((Set.ncard_pos (Set.toFinite _)).2 ⟨1, by rw [Set.mem_setOf_eq, map_one]; rfl⟩)) (by omega)
end ProPGrothendieck.NodalCurveReduction
