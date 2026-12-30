import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFour.Part02

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter Topology IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
theorem inertiaProPTameLayersGood_of_layerLevelsStatement (km : Z.TowerLayersStatement) (ly : LayerLevelsStatement) (_ : CurvesPositiveChar.U0) (ug : CurvesPositiveChar.UnramifiedCoveringsAreGood) : InertiaProPTameLayersGood := by
  intro p _ X
  refine ⟨fun d => inertia_tendsto_pow_prime_pow_one X, fun V n => ⟨(Gd_and_Fe_of_KM_LY_UG n km ly ug).1, fun y => ?_⟩⟩
  obtain ⟨R, r, -⟩ := exists_valuationSubring_of_isNonarchimedean X.v X.gd.1
  obtain ⟨u, m, h⟩ := T.L.section12_lemma4 (H.pullbackTower₂ X (.id _) continuous_id Function.injective_id) V.toOpenSubgroup R (R.comap (X.T.af y : X.T.KK →+* X.T.KK)) fun z m =>
    (r z).trans ((towerAction_mem_and_valuation_eq (Gd_and_Fe_of_KM_LY_UG n km ly ug).2 y z m).2 ▸ (r _).symm)
  replace h (z) (k : X.v z ≤ 1) : X.v (X.T.af (y * u) z) ≤ 1 := by
    rw [map_mul]
    exact (r _).1 ((h z).2 ((r z).2 k))
  refine ⟨y * u, fun a => ?_, by rw [mul_inv_rev, ← mul_assoc]; exact V.isNormal'.conj_mem _ (inv_mem m) y⟩
  by_cases a0 : a = 0
  · simp [a0]
  obtain ⟨c, c0, e⟩ := H.hasValueOfConstant_tower X (Gs_v_x X) a a0
  have c1 := norm_pos_iff.2 c0
  have k1 := h (a / algebraMap _ _ c) (by rw [map_div₀, e, X.gd.2.1, div_self c1.ne'])
  have k2 := h (algebraMap _ _ c / a) (by rw [map_div₀, e, X.gd.2.1, div_self c1.ne'])
  rw [map_div₀, map_div₀, X.T.lin.1, X.gd.2.1] at k1 k2
  exact e ▸ le_antisymm ((div_le_one c1).1 k1) ((div_le_one (X.v.pos ((_root_.map_ne_zero _).2 a0))).1 k2)
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
