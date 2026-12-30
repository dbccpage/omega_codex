import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.FrameLattice.LatticeIntegralMatrices

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.GaussFields.H1 AbsoluteGrothendieck.UltrametricPolydiscs

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] {h : ℕ}

def thetaColumns (T : Tilt p K E) (F : Matrix (Fin h) (Fin h) (WittVectorUnitBall p E)) : Fin h → Fin h → K :=
  fun (l m : Fin h) => T.th (F m l)

theorem th_mulVec (T : Tilt p K E) (F : Matrix (Fin h) (Fin h) (WittVectorUnitBall p E)) (z : Fin h → WittVectorUnitBall p E) :
    (fun m : Fin h => T.th ((F.mulVec z) m)) = ∑ l : Fin h, T.th (z l) • thetaColumns T F l := by
  ext m
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, thetaColumns, mul_comm]

theorem theta_mulVec_mem_span_thetaColumns (T : Tilt p K E) (F : Matrix (Fin h) (Fin h) (WittVectorUnitBall p E)) (z : Fin h → WittVectorUnitBall p E) :
    (fun m : Fin h => T.th ((F.mulVec z) m)) ∈
      Submodule.span (unitBallValuationSubring₃ K) (Set.range (thetaColumns T F)) := by
  rw [mem_span_unitBallValuationSubring_iff]
  exact ⟨fun l : Fin h => T.th (z l), fun l : Fin h => T.th_le _, th_mulVec T F z⟩

theorem exists_theta_mulVec_of_mem_span_thetaColumns (T : Tilt p K E) (F : Matrix (Fin h) (Fin h) (WittVectorUnitBall p E)) {x : Fin h → K}
    (hx : x ∈ Submodule.span (unitBallValuationSubring₃ K) (Set.range (thetaColumns T F))) :
    ∃ z : Fin h → WittVectorUnitBall p E, x = fun m : Fin h => T.th ((F.mulVec z) m) := by
  obtain ⟨c, hc, rfl⟩ := (mem_span_unitBallValuationSubring_iff _ _).1 hx
  choose z hz using fun l : Fin h => T.th_onto (c l) (hc l)
  refine ⟨z, ?_⟩
  rw [th_mulVec]
  simp only [hz]

theorem exists_ne_zero_norm_mul_le_one (u : Fin h → K) : ∃ c : K, c ≠ 0 ∧ ∀ m : Fin h, ‖c * u m‖ ≤ 1 := by
  have hS : (0 : ℝ) < 1 + ∑ m : Fin h, ‖u m‖ := by positivity
  obtain ⟨c, hc0, hc1⟩ := NormedField.exists_norm_lt K (one_div_pos.mpr hS)
  refine ⟨c, norm_pos_iff.mp hc0, fun m => ?_⟩
  rw [norm_mul]
  have hm : ‖u m‖ ≤ ∑ m : Fin h, ‖u m‖ :=
    Finset.single_le_sum (f := fun m : Fin h => ‖u m‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ m)
  rw [lt_div_iff₀ hS] at hc1
  calc ‖c‖ * ‖u m‖ ≤ ‖c‖ * (1 + ∑ m : Fin h, ‖u m‖) := by gcongr; linarith
    _ ≤ 1 := hc1.le

end

end

end AbsoluteGrothendieck.TiltCurvesLeaf
