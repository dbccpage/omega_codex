import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Kronecker
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Marginal

namespace FiniteCoverTheory.Isolation.Small
open MeasureTheory Finset unitInterval

theorem volume_abs_sum_lt_le {m : ℕ} (a : Fin m → ℝ) {r : Fin m} {B γ : ℝ} (h : 1 ≤ B * |a r|) :
    volume {α : Fin m → I | |∑ s, α s * a s| < γ} ≤ .ofReal (2 * (B * γ)) := by
  have z : a r ≠ 0 := fun z => by norm_num [z] at h
  have pos : 0 < B := pos_of_mul_pos_left (one_pos.trans_le h) (abs_nonneg _)
  set A := {α : Fin m → I | |∑ s, α s * a s| < γ}
  have M : MeasurableSet A := measurableSet_lt (by fun_prop) measurable_const
  rw [← lintegral_indicator_one M]
  refine (lintegral_le_of_lmarginal_le {r} (g := fun _ => .ofReal (2 * (B * γ))) (measurable_one.indicator M) measurable_const fun α => ?_).trans (by simp)
  simp only [lmarginal_singleton, lintegral_const, measure_univ, mul_one]
  refine (lintegral_indicator_one (M.preimage (measurable_update α (a := r)))).trans_le ?_
  set b := ∑ s ∈ univ.erase r, α s * a s
  rw [volume_apply, ← Real.volume_ball (-(b / a r))]
  refine measure_mono ?_
  rintro _ ⟨y, l, rfl⟩
  have e : ∑ s, (Function.update α r y s : I) * a s = a r * (y + b / a r) := by
    rw [← add_sum_erase _ _ (mem_univ r), mul_add, mul_div_cancel₀ _ z, Function.update_self, mul_comm]
    exact congrArg _ (sum_congr rfl fun s n => by rw [Function.update_of_ne (ne_of_mem_erase n)])
  have l : |a r| * |y + b / a r| < γ := by rwa [← abs_mul, ← e]
  rw [Metric.mem_ball, Real.dist_eq, sub_neg_eq_add]
  nlinarith [abs_nonneg (y + b / a r)]

theorem volume_not_spread {ι : Type} [Fintype ι] {t m : ℕ} {v : ι → ℝ} (ht : 4 ≤ t) (h : Spread t (2 ^ m)⁻¹ v) :
    volume {α : Fin m → I | ¬ Spread t (2 ^ (12 * t * (m * Fintype.card ι)))⁻¹ fun x : Fin m × ι => α x.1 * v x.2} ≤ .ofReal (2 ^ t)⁻¹ := by
  classical
  rcases isEmpty_or_nonempty (Fin m × ι) with e | e
  · simp [Spread, Subsingleton.elim _ (0 : Fin m × ι → ℤ)]
  have one : 0 < m * Fintype.card ι := by simpa using Fintype.card_pos (α := Fin m × ι)
  have le : m ≤ m * Fintype.card ι := Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left one)
  set N := m * Fintype.card ι
  set γ : ℝ := (2 ^ (12 * t * N))⁻¹
  let C := (Fintype.piFinset fun _ : Fin m × ι => Icc (-2 ^ (10 * t) : ℤ) (2 ^ (10 * t))).erase 0
  have mem {c} : c ∈ C ↔ c ≠ 0 ∧ ∀ x, |c x| ≤ 2 ^ (10 * t) := by simp only [C, mem_erase, Fintype.mem_piFinset, mem_Icc, abs_le]
  have card : #C ≤ 2 ^ ((10 * t + 2) * N) := by
    refine card_erase_le.trans ?_
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_prod, Fintype.card_fin, pow_mul _ _ N]
    refine Nat.pow_le_pow_left ?_ _
    rw [Int.card_Icc, Int.toNat_le]
    push_cast
    rw [pow_add]
    linarith [one_le_pow₀ (n := 10 * t) (one_le_two (α := ℤ))]
  calc _ ≤ volume (⋃ c ∈ C, {α : Fin m → I | |∑ r, α r * ∑ i, c (r, i) * v i| < γ}) := measure_mono fun α n => ?_
    _ ≤ ∑ c ∈ C, .ofReal (2 * (2 ^ m * γ)) := (measure_biUnion_finset_le _ _).trans (sum_le_sum fun c k => ?_)
    _ ≤ _ := ?_
  · simp only [Spread, Set.mem_ofPred_eq, not_forall, not_le] at n
    obtain ⟨c, z, b, l⟩ := n
    refine Set.mem_biUnion (mem.2 ⟨z, b⟩) ?_
    simpa only [Set.mem_ofPred_eq, Fintype.sum_prod_type, mul_sum, mul_left_comm] using l
  · obtain ⟨x, z⟩ := Function.ne_iff.1 (mem.1 k).1
    exact volume_abs_sum_lt_le _ (r := x.1) ((inv_le_iff_one_le_mul₀' (by positivity)).1
      (h (fun i => c (x.1, i)) (Function.ne_iff.2 ⟨x.2, z⟩) fun i => (mem.1 k).2 _))
  · rw [sum_const, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    grw [card]
    push_cast
    rw [← mul_assoc, ← mul_assoc, mul_inv_le_iff₀ (by positivity), le_inv_mul_iff₀ (by positivity), ← pow_succ, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ one_le_two (by nlinarith)

end FiniteCoverTheory.Isolation.Small
