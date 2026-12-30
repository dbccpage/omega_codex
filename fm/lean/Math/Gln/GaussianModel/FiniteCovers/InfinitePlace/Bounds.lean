import Gln.GaussianModel.FiniteCovers.InfinitePlace.Plane
import Gln.GaussianModel.FiniteCovers.Cells.LinearFlows

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations Filter MeasureTheory Set
open scoped ENNReal NNReal ComplexConjugate
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}

theorem Infinity.tsum_min_le {N : ℝ} (one : 1 ≤ N) : ∑' k : ℕ, ENNReal.ofReal (min 1 (N * 2⁻¹ ^ k)) ≤ .ofReal (2 * Real.log N + 3) := by
  obtain ⟨n, lo, hi⟩ := exists_nat_pow_near one one_lt_two
  have log := Real.log_le_log (by positivity) lo
  rw [Real.log_pow] at log
  rw [← ENNReal.summable.sum_add_tsum_nat_add' (k := n + 1)]
  calc _ ≤ ∑ _ ∈ Finset.range (n + 1), 1 + ∑' k : ℕ, ENNReal.ofReal (2⁻¹ ^ k) := ?_
    _ = .ofReal (n + 1 + 2) := by simp [ENNReal.ofReal_add, add_nonneg, ENNReal.ofReal_inv_of_pos, ENNReal.inv_pow]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [Real.log_two_gt_d9, n.cast_nonneg (α := ℝ)])
  gcongr with k _ k
  · simp
  grw [min_le_right, hi.le, pow_add _ k, mul_left_comm]; simp

namespace Plane
variable (P : Plane L Z) [h : P.HasInfinity]

theorem periods_gauss (G : P.Gauss) (v) : (∀ z ∈ P.c.stab v, |Z.pos z| < Real.log 2 → Z.pos z = 0) ∨
    ∃ g ∈ G.H, ∀ z ∈ P.c.stab v, z ∈ G.H → ∃ u : ℂˣ, G.χ z = u ∧ z = g * P.ι u * g⁻¹ := by
  obtain ⟨j, -, swap, per⟩ := h.periods
  have mem (u) : P.ι u ∈ G.H := by_contra fun n => u.ne_zero ((G.infinity u).symm.trans (G.zero n))
  have inner {g} (m : g ∈ G.H) (u) : G.χ (g * P.ι u * g⁻¹) = u := by
    rw [G.mul _ (mul_mem m (mem u)), G.mul _ m, mul_right_comm, ← G.mul _ m, mul_inv_cancel, ← map_one P.ι, G.infinity, G.infinity]; simp
  have out : j ∉ G.H := fun m => by simpa [swap, G.infinity, neg_eq_self] using inner m (.mk0 _ Complex.I_ne_zero)
  have two {a b} : a * b ∈ G.H ↔ (a ∈ G.H ↔ b ∈ G.H) := Subgroup.mul_mem_iff_of_index_two G.index
  refine (per v).imp_right fun ⟨g, k⟩ => ?_
  have all (z) (s : z ∈ P.c.stab v) (m : z ∈ G.H) : ∃ u, z = g * P.ι u * g⁻¹ :=
    (k z s).imp fun u e => e.resolve_right fun e => by simp [e, two, mem, out] at m
  by_cases m : g ∈ G.H
  · exact ⟨g, m, fun z s i => let ⟨u, e⟩ := all z s i; ⟨u, e ▸ inner m u, e⟩⟩
  have m' : g * j ∈ G.H := by simp [two, m, out]
  refine ⟨_, m', fun z s i => ?_⟩
  obtain ⟨u, rfl⟩ := all z s i
  have e : g * P.ι u * g⁻¹ = g * j * P.ι (star u) * (g * j)⁻¹ := by
    conv_lhs => rw [← star_star u, ← swap]
    group
  exact ⟨_, e ▸ inner m' _, e⟩

variable [Linear Z]

theorem lintegral_min_le (b : ℝ) : ∃ C > 0, ∀ N ≥ 1, ∫⁻ z in {z | |Z.pos z| ≤ b}, .ofReal (min 1 (N * dist z 1)) ∂P.c.κTotal ≤
    .ofReal (C * Real.log (2 * N)) := by
  obtain ⟨C, le⟩ := h.lintegral_le b
  obtain ⟨K, one, lip⟩ := Linear.lipschitz_units P.ι
  have := Real.log_nonneg one
  refine ⟨(C + 1) * (10 + 4 * Real.log K), by positivity, fun N n => ?_⟩
  refine (le _ 1 (fun k => .ofReal (min 1 (2 * N * K * 2⁻¹ ^ k))) (by simp) fun k g u d => ENNReal.ofReal_le_ofReal ?_).trans ?_
  · obtain _ | k := k
    · exact (min_le_left ..).trans (le_min le_rfl (by rw [pow_zero]; nlinarith))
    grw [Cells.dist_conj, lip u (d.trans (pow_le_of_le_one (by simp) (by norm_num) k.succ_ne_zero)), d, ← mul_assoc]
    gcongr; linarith
  have l : 2⁻¹ ≤ Real.log (2 * N) := by linarith [Real.log_two_gt_d9, Real.log_le_log two_pos (show 2 ≤ 2 * N by linarith)]
  grw [Infinity.tsum_min_le (by nlinarith)]
  rw [Real.log_mul (by positivity) (by positivity), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by linarith), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg, mul_assoc]
  gcongr .ofReal (?_ * ?_) <;> nlinarith

theorem measure_le_log (b : ℝ) : ∃ C > 0, ∀ η ∈ Ioc (0 : ℝ) 1, P.c.κTotal {z | |Z.pos z| ≤ b ∧ η ≤ dist z 1} ≤ .ofReal (C * Real.log (2 / η)) := by
  obtain ⟨C, p, le⟩ := P.lintegral_min_le b
  refine ⟨C, p, fun η m => le_trans ?_ (le η⁻¹ (one_le_inv_iff₀.2 m))⟩
  refine le_trans ?_ (meas_le_lintegral₀ (s := {z | η ≤ dist z 1}) (by fun_prop) fun z l => by simpa [one_le_inv_mul₀ m.1])
  exact le_trans (measure_mono fun _ => And.symm) (Measure.le_restrict_apply ..)

end Plane
end FiniteCoverTheory
