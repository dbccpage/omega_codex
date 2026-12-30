import Gln.GaussianModel.AllRanks.Column.Approximation

set_option backward.isDefEq.respectTransparency false

namespace Grand.Refine
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Cusp.Spectrum Matrix Filter Topology Column
open RamanujanBound.Cusp.Volume (corner map_corner det_corner continuous_corner)
open scoped Classical MatrixGroups

variable {k : ℕ} {F : Type} [Field F] [NumberField F] {g : GA k F} {H : Subgroup (GA k F)} (closed : IsClosed (H : Set (GA k F)))
  (step : ∀ {a b : Fin k} (h : a ≠ b) c, (SpecialLinearGroup.transvection h c).toGL ∈ H)
include step

theorem local_mem (v : Place F) (s : SL(k, v.adicCompletion F)) : matrixAt v s.toGL ∈ H := by
  refine mem_of_transvection (H := H.comap ((matrixAt v).comp SpecialLinearGroup.toGL)) (fun {a b} h c => ?_) s
  rw [Subgroup.mem_comap]
  convert step h (adeleAt v c) using 1
  refine Units.ext (Matrix.ext fun r s => (matrixAt_apply ..).trans ?_)
  change _ + adeleAt v (Matrix.transvection a b c r s - _) = Matrix.transvection a b _ r s
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply, Matrix.one_apply]
  split_ifs <;> simp

include closed

theorem finite_mem (r : compArch g = 1) (d : g.det = 1) : g ∈ H := by
  refine closed.closure_subset (mem_closure_iff_nhds_one.2 fun V m => ?_)
  obtain ⟨N, ne, s⟩ := exists_principal_subset m
  have (S : Finset (Place F)) : ∃ h ∈ H, compArch h = 1 ∧ ∀ v, comp v h = if v ∈ S then comp v g else 1 := by
    induction S using Finset.induction with
    | empty => exact ⟨1, by simp⟩
    | insert v S o ih =>
      obtain ⟨h, m, a, b⟩ := ih
      have e : (comp v g).1.det = 1 := ((ev v).map_det g.1).symm.trans ((congrArg (ev v ·.1) d).trans (map_one _))
      have := local_mem step v ⟨_, e⟩
      rw [show SpecialLinearGroup.toGL ⟨_, e⟩ = comp v g from Units.ext rfl] at this
      exact ⟨_, mul_mem m this, by simpa, fun w => by obtain rfl | n := eq_or_ne w v <;> simp [*]⟩
  have f := eventually_cofinite.1 ((eventually_near ne g⁻¹).and (eventually_near ne g))
  obtain ⟨h, m, a, b⟩ := this f.toFinset
  refine ⟨h, m, s (mem_principal.2 ⟨by simp [a, r], fun v => ?_⟩)⟩
  rw [map_div, b]
  split_ifs with o
  · simp
  · simpa using o

theorem special_mem [NeZero k] (rat : ∀ γ, global γ ∈ H) (d : g.det = 1) : g ∈ H := by
  suffices g * (corner 0 g.det)⁻¹ ∈ H by rwa [d, map_one, inv_one, mul_one] at this
  refine finite_induction (P := fun g => g * (corner 0 g.det)⁻¹ ∈ H)
    (closed.preimage (f := fun g : GA k F => g * (corner 0 g.det)⁻¹) (continuous_id.mul ((continuous_corner 0).comp GeneralLinearGroup.continuous_det).inv)) (fun δ f r => ?_) g
  have c : compArch (corner (0 : Fin k) f.det) = 1 := (map_corner ..).trans <| by
    rw [← GeneralLinearGroup.map_det, show GeneralLinearGroup.map arch f = 1 from r, map_one, map_one]
  rw [map_mul, map_mul, _root_.mul_inv_rev, GeneralLinearGroup.map_det, ← map_corner, mul_assoc, ← mul_assoc f]
  exact mul_mem (rat δ) (mul_mem (finite_mem closed step (by rw [map_mul, map_inv, c, r, mul_inv_cancel]) (by rw [map_mul, map_inv, det_corner, mul_inv_cancel])) (inv_mem (rat _)))

end Grand.Refine
