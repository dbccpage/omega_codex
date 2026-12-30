import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.CharacterDiscRestriction.RestrictedSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements

namespace AbsoluteGrothendieck.ConstantClassPlane.Ona
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology
open Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem toPl_exM_sub_one {K : Type} [NontriviallyNormedField K] [CharZero K] (b c : K) :
    toPlaneSeries (exM b c - 1) = ex b c - 1 := by
  obtain ⟨e, he, -⟩ := exists_equiv_eq_toPl (K := K)
  rw [← he, map_sub, map_one, he]
  congr 1
  refine co_ext fun i j => ?_
  rw [co_ex]
  simp only [co, toPlaneSeries, PowerSeries.coeff_mk]
  show exM b c _ = _
  simp [exM]

theorem hasSubst_linearExp_sub_one_of_field {K : Type} [Field K] (b c : Fin h → K) : MvPowerSeries.HasSubst (fun i => exM (b i) (c i) - 1) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
    rw [map_sub, map_one, sub_eq_zero]
    show exM (b i) (c i) 0 = 1
    simp [exM]

theorem characterDiscRestriction_holds : Ona_Cut p := by
  intro X M z s H b hP n
  obtain ⟨⟨j, hj, hC⟩, -, -, -, -, -, -, hD, -⟩ := hP
  have hX : ∀ i, j (MvPowerSeries.X i) = ex (s.β (Pi.single i 1)) (s.γ (Pi.single i 1)) - 1 := by
    intro i
    rw [hj, Src.onP, MvPowerSeries.map_X, MvPowerSeries.subst_X (hasSubst_linearExp_sub_one_of_field _ _)]
    exact toPl_exM_sub_one _ _
  obtain ⟨r, hr, hr0, h1⟩ := exists_radius_isRestricted_mem_levelRing (s.pb H b) n j hC hX (fun k f hf => by
    have := hD k f hf
    rw [← hj] at this; exact this)
  refine ⟨fun f hf => ?_, fun f => ?_⟩
  · rw [← hj]; exact (h1 f (hf r hr)).1
  · have h2 : ∀ I, ‖MvPowerSeries.coeff I (MvPowerSeries.map (GaussFieldAbelConverse.zc p) f)‖ ≤ 1 := fun I => by
      rw [MvPowerSeries.coeff_map, AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction.norm_zc₂]; exact PadicInt.norm_le_one _
    have h3 := h1 _ (isRestricted_of_norm_coeff_le_one hr0 hr.2.1 h2)
    rw [Src.iwasawaToPlane, ← hj]
    exact ⟨h3.1, h3.2 h2⟩

end
end AbsoluteGrothendieck.ConstantClassPlane.Ona
