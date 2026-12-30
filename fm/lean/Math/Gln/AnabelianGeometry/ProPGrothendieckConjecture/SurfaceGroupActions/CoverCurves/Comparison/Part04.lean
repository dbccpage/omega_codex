import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower.J
open scoped Pointwise
theorem dc4_of_dc1 : FunctionAndNormValues₂ → EmbeddedFunctionFieldPlaces → VertexFunctionFields → NodalLayerPointsFunctions → NodalLayerSheets := by
  intro _ hA hB h1 p _ _ Q G _ _ _ _ _ _ _ g h r x hQ hL S L U
  obtain ⟨d0, -, -, d1⟩ := h1 p Q G g h r x hQ hL S L
  obtain ⟨z, ρ, u, ok⟩ := U
  obtain ⟨f, v, V, hV, e0⟩ := d0 z
  have ov W (w : IsPlaceTrivialOnConstants ℚ_[p] W) := L.exists_place_over_layer_point w (d1 f v W w).1
  obtain ⟨P, o, e1⟩ := ov V hV
  obtain rfl : z = ⟨L.cm f v, P⟩ := e0.symm.trans e1
  obtain ⟨-, b1, b2, b3, -⟩ := hB p Q G g h r x hQ hL S v
  obtain ⟨a0, a1, -, -, -, -, a2⟩ := hA p S.X _ (L.em f v)
  obtain ⟨ρ0, k1, k2⟩ : CoordinatisedFunctionField.IsSheetFunction P (‖·‖ ≤ 1) (‖·‖ < 1) L.B ρ (u (L.cm f v)) := ok
  have tx := L.tx f v
  have mt {W R} (o : Ovp (L.em f v) W R) : (L.X.C _).x ∈ R.1 ↔ S.t ∈ W := tx ▸ o _
  have et {W R} (w : IsPlaceTrivialOnConstants ℚ_[p] W) (o : Ovp (L.em f v) W R) (m : S.t ∈ W) : CoordinatisedFunctionField.ev R (L.X.C _).x = S.X.ev W S.t := tx ▸ (a2 W R w o).2.1 _ ((mt o).2 m)
  have eV := et hV o ((mt o).1 k1.1)
  have D (y : Qb p) : y ∈ Metric.closedBall (S.X.ev V S.t) ‖ρ‖ ↔ ‖(y - CoordinatisedFunctionField.ev P (L.X.C _).x) / ρ‖ ≤ 1 := by
    rw [mem_closedBall_iff_norm, eV, norm_div, div_le_one (norm_pos_iff.2 ρ0)]
  have ub {W R} (w : IsPlaceTrivialOnConstants ℚ_[p] W) (o : Ovp (L.em f v) W R) (m : S.t ∈ W) (d : S.X.ev W S.t ∈ Metric.closedBall (S.X.ev V S.t) ‖ρ‖) :
      L.em f v (u _) ∈ W ∧ CoordinatisedFunctionField.ev R (u _) = S.X.ev W (L.em f v (u _)) ∧ (‖CoordinatisedFunctionField.ev R (u _)‖ < 1 ∨ ‖CoordinatisedFunctionField.ev R (u _) - 1‖ < 1) := by
    obtain ⟨c1, c2⟩ := (k2 _ ((D _).1 d)).2.2 R (by rw [CoordinatisedFunctionField.xp, if_pos ((mt o).2 m), et w o m])
    exact ⟨(o _).1 c1, (a2 W R w o).2.1 _ c1, c2⟩
  have key {W R} (w : IsPlaceTrivialOnConstants ℚ_[p] W) (o : Ovp (L.em f v) W R) : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc S.X S.t V ρ (L.em f v (u _)) ↔ R ∈ CoordinatisedFunctionField.U P (‖·‖ ≤ 1) (‖·‖ < 1) ρ (u _) := by
    constructor
    · rintro ⟨⟨-, m, d⟩, n⟩
      exact ⟨(mt o).2 m, by rw [et w o m]; exact (D _).1 d, by rw [(ub w o m d).2.1]; exact n⟩
    · rintro ⟨m, d, n⟩
      have m := (mt o).1 m
      rw [et w o m] at d
      exact ⟨⟨w, m, (D _).2 d⟩, by rw [← (ub w o m ((D _).2 d)).2.1]; exact n⟩
  have nb y (d : y ∈ Metric.closedBall (S.X.ev V S.t) ‖ρ‖) : y ∉ S.B := by rw [L.bb]; exact (k2 _ ((D _).1 d)).1
  refine ⟨⟨f, v, V, ρ, L.em f v (u _), ρ0, (key hV o).2 k1, (L.rng f v _).1 ⟨_, rfl⟩, fun y d => ⟨nb y d, ?_, ?_⟩, fun s hs W hW hW' => ?_⟩, rfl, e1, ?_⟩
  · obtain ⟨R, ⟨c1, c2⟩, -⟩ := (k2 _ ((D _).1 d)).2.1
    obtain ⟨W, w, o'⟩ := a1 R
    exact ⟨W, (key w o').2 c1, (et w o' ((mt o').1 c1.1)).symm.trans c2⟩
  · rintro W ⟨w, m, rfl⟩
    obtain ⟨R, o', -⟩ := a0 W w
    obtain ⟨c1, c2, c3⟩ := ub w o' m d
    exact ⟨c1, c2 ▸ c3⟩
  · have w := hW.1.1
    obtain ⟨R, o1, -⟩ := a0 W w
    obtain ⟨R', o2, -⟩ := a0 _ hW'.1.1
    have e : S.X.ev (s • W) S.t = S.X.ev W S.t := (smul_mem_PP_of_mem_Fx_insert_Cs (Z := {S.X.ev W S.t}) hs ⟨w, hW.1.2.1, rfl⟩).2.2
    obtain rfl : R = R' := (k2 _ ((D _).1 hW.1.2.2)).2.1.unique ⟨(key w o1).1 hW, et w o1 hW.1.2.1⟩ ⟨(key hW'.1.1 o2).1 hW', (et hW'.1.1 o2 hW'.1.2.1).trans e⟩
    obtain ⟨s', m', e'⟩ := (a2 W R w o1).1 _ o2
    obtain ⟨j1, j2⟩ := (b1 s').1 (Fx_le_Fx_of_subset (fun y hy => (L.rng f v y).2 hy) m')
    have fx : (s'⁻¹ * s) • W = W := by rw [mul_smul, ← e', inv_smul_smul]
    have sub : insert S.t S.X.ConstantField₃ ⊆ (S.M v : Set S.X.Ω) := Set.insert_subset (S.curveCondition v).1 (by rintro _ ⟨a, rfl⟩; exact (S.M v).algebraMap_mem a)
    have n := nb _ hW.1.2.2
    have m2 := S.et v W ⟨w, hW.1.2.1, n⟩ _ (mul_mem (inv_mem (Fx_le_Fx_of_subset sub j1)) hs) fx
    have := S.mul v _ j1 _ m2
    rw [b2 W w (fun k => n (b3 W k).2.2) _ m2 fx, mul_inv_cancel_left, mul_one] at this
    exact ⟨by simpa using mul_mem j1 m2, this ▸ j2⟩
  · ext y
    constructor
    · rintro ⟨W, hW, rfl⟩
      obtain ⟨R, o', e'⟩ := ov W hW.1.1
      exact ⟨R, (key hW.1.1 o').1 hW, e'.symm⟩
    · rintro ⟨R, hR, rfl⟩
      obtain ⟨W, w, o'⟩ := a1 R
      obtain ⟨R', o'', e'⟩ := ov W w
      exact ⟨W, (key w o').2 hR, e'.trans (by rw [(a0 W w).unique o'' o'])⟩
end ProPGrothendieck.NodalCurveReduction
