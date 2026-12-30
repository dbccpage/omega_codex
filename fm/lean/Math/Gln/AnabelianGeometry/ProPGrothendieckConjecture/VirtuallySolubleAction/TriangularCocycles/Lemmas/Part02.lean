import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Cocycles

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Matrix Filter Topology
theorem limitCocycleContinuous_holds : LimitCocycleContinuous := by
  intro p _ U S _ _ _ _ _ ρ b f c r1 m cf t
  have b1 : b 1 = 0 := by simpa [r1] using (m 1 1).2
  have k : Tendsto b (𝓝 1) (𝓝 0) := Metric.tendsto_nhds.2 fun ε e => by
    have e4 : 0 < ε / 4 := by positivity
    obtain ⟨n, y, h⟩ := nonempty_interior_of_iUnion_of_closed (f := fun n => ⋂ j ≥ n, {y | dist (f j y) (f n y) ≤ ε / 4})
      (fun n => isClosed_biInter fun j _ => isClosed_le ((cf j).dist (cf n)) continuous_const) (Set.eq_univ_of_forall fun y => by
        obtain ⟨n, h⟩ := Metric.cauchySeq_iff'.1 (tendsto_pi_nhds.1 t y).cauchySeq _ e4
        exact Set.mem_iUnion.2 ⟨n, Set.mem_iInter₂.2 fun j l => (h j l).le⟩)
    have q : ∀ z ∈ interior (⋂ j ≥ n, {y | dist (f j y) (f n y) ≤ ε / 4}), dist (b z) (f n z) ≤ ε / 4 := fun z o =>
      le_of_tendsto ((tendsto_pi_nhds.1 t z).dist tendsto_const_nhds) ((eventually_ge_atTop n).mono fun j l => Set.mem_iInter₂.1 (interior_subset o) j l)
    have u : Tendsto (· * y) (𝓝 1) (𝓝 y) := (continuous_mul_const y).tendsto' _ _ (one_mul y)
    have v : Tendsto (fun z => ρ z *ᵥ b y) (𝓝 1) (𝓝 (b y)) := (c.matrix_mulVec continuous_const).tendsto' _ _ (by simp [r1])
    filter_upwards [u (isOpen_interior.mem_nhds h), Metric.tendsto_nhds.1 (((cf n).tendsto y).comp u) _ e4, Metric.tendsto_nhds.1 v _ e4] with z a a' a''
    have := q _ a
    have := q _ h
    have := dist_triangle4 (b (z * y)) (f n (z * y)) (f n y) (b y)
    have := dist_triangle_right (b (z * y)) (ρ z *ᵥ b y) (b y)
    rw [dist_comm (f n y)] at *
    rw [Function.comp_apply] at a'
    rw [show dist (b z) 0 = dist (b (z * y)) (ρ z *ᵥ b y) by simp [(m z y).2]]
    linarith
  refine continuous_iff_continuousAt.2 fun x => ?_
  have := (((continuous_const (y := ρ x)).matrix_mulVec continuous_id).tendsto _ |>.comp (k.comp ((continuous_const_mul x⁻¹).tendsto' x _ (inv_mul_cancel x)))).const_add (b x)
  simp only [id, mulVec_zero, add_zero, Function.comp_apply, ← (m _ _).2, mul_inv_cancel_left] at this
  exact this
end ProPGrothendieck.VirtuallySolubleAction
