import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.CharacterDiscRestriction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.Statement

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Ona
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology
open Classical

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem character_disc_functions_restrict_to_levels_atEveryPrime : Ona_Cut_atEveryPrime p := by
  intro X M z s H b hP n
  obtain ⟨⟨j, hj, hC⟩, -, -, -, -, -, -, hD, -⟩ := hP
  have hX : ∀ i, j (MvPowerSeries.X i) = ex (s.β (Pi.single i 1)) (s.γ (Pi.single i 1)) - 1 := by
    intro i
    rw [hj, SrcAtEveryPrime.onP, MvPowerSeries.map_X, MvPowerSeries.subst_X (hasSubst_linearExp_sub_one_of_field _ _)]
    exact toPl_exM_sub_one _ _
  obtain ⟨r, hr, hr0, h1⟩ := exists_radius_isRestricted_mem_levelRing_atEveryPrime (s.pb H b) n j hC hX (fun k f hf => by
    have := hD k f hf
    rw [← hj] at this; exact this)
  refine ⟨fun f hf => ?_, fun f => ?_⟩
  · rw [← hj]; exact (h1 f (hf r hr)).1
  · have h2 : ∀ I, ‖MvPowerSeries.coeff I (MvPowerSeries.map (GaussFieldAbelConverse.zc p) f)‖ ≤ 1 := fun I => by
      rw [MvPowerSeries.coeff_map, AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction.norm_zc₂]; exact PadicInt.norm_le_one _
    have h3 := h1 _ (isRestricted_of_norm_coeff_le_one hr0 hr.2.1 h2)
    rw [SrcAtEveryPrime.iwasawaToPlane, ← hj]
    exact ⟨h3.1, h3.2 h2⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Ona

end
