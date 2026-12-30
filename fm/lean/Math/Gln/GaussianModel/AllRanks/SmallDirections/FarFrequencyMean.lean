import Gln.GaussianModel.AllRanks.SmallDirections.PoissonSums
import Gln.GaussianModel.AllRanks.SmallDirections.VanishingApproximation
import Gln.GaussianModel.AllRanks.SmallDirections.ChebyshevMean
import Gln.GaussianModel.AllRanks.Theta.GeneralPoints

noncomputable section

namespace Grand

open Finset Filter Topology Scalar Test 𝔸
open scoped BigOperators

variable {n N M : ℕ} {R : ℝ}

namespace Scalar

theorem card_rat_le (z : N ≠ 0) (r : 1 ≤ R) {β : Type} {s : Finset β} {q : β → Fin n → ℚ} (inj : q.Injective) {y} (h : ∀ t ∈ s, rat (q t) + y ∈ box n R N) :
    (#s : ℝ) ≤ (6 * N) ^ n * R ^ n := by
  obtain rfl | ⟨a, m⟩ := s.eq_empty_or_nonempty
  · simp; positivity
  have : #s ≤ #((cube n (2 * R * N * 1)).image (frac N)) := card_le_card_of_injOn (q · - q a) (fun t k => mem_image.2 (exists_frac z one_pos (by
    rw [show addr 1 (q t - q a) = rat (q t) + y - (rat (q a) + y) by ext <;> simp [addr_apply]]
    exact ⟨by grw [map_sub, norm_sub_le, (h t k).1, (h a m).1, two_mul], sub_mem (h t k).2 (h a m).2⟩))) (sub_left_injective.comp inj).injOn
  have o : (1 : ℝ) ≤ N := mod_cast z.bot_lt
  grw [this, card_image_le, card_cube_le' (by nlinarith), ← mul_pow]; gcongr 1; linarith

variable (n) in
theorem spread_rat (z : N ≠ 0) : ∃ A ≥ (0 : ℝ), ∀ {β : Type} (s : Finset β) (q : β → Fin n → ℚ) (y) (R : ℝ) (M : ℕ), q.Injective → 1 ≤ R → M ≠ 0 → N ∣ M →
    (∀ t ∈ s, rat (q t) + y ∈ box n R M) → Spread (fun x => ∑ t ∈ s, major N (rat (q t) + y + x)) (A * (R * M) ^ n) := by
  classical
  obtain ⟨A, p, near⟩ := sum_major_le n
  obtain ⟨B, p', far⟩ := Spread.major n
  refine ⟨(6 * N) ^ n * (A * 2 ^ n + 2 ^ (n + 1 / 2 : ℝ) * B), by positivity, fun s q y R M inj r w d h => ?_⟩
  refine (((Spread.box (R := 2 * R) (by linarith) w).const_mul (a := A * (6 * N) ^ n) (by positivity)).add
    ((far M w).const_mul (a := (6 * N) ^ n * R ^ n * 2 ^ (n + 1 / 2 : ℝ)) (by positivity))).mono (fun x => ?_) (le_of_eq (by ring))
  by_cases m : finite x ∈ lattice (Fin n) (M : ℚ)⁻¹; swap
  · rw [sum_eq_zero fun t k => show major N (rat (q t) + y + x) = 0 from ite_eq_right fun l => m ((add_mem_cancel_left (h t k).2).1 (lattice_inv_le d w l))]; simp [major, mem_box, m]
  have := weight_pos x
  obtain l | l := le_or_gt ‖real x‖ (2 * R)
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (major_nonneg ..))
    simpa [mem_box, l, m, add_assoc] using near s 1 (fun t => rat (q t) + (y + x)) N ((6 * N) ^ n) (by simp) fun R r => by
      simp only [Pi.one_apply, sum_const, nsmul_one]
      grw [card_rat_le z r inj fun t k => (mem_filter.1 k).2, ← Real.one_le_rpow r (by simp), mul_one]
  refine le_add_of_nonneg_of_le (by simp [mem_box, l.not_ge]) ?_
  simp only [major, ← sum_filter, m, ↓reduceIte]
  grw [sum_le_sum fun t k => weight_le_mul (x := rat (q t) + y + x) (y := x) (c := 2) (by
    rw [map_add]; linarith [(h t (mem_filter.1 k).1).1, norm_le_add_norm_add' (real (rat (q t) + y)) (real x)]), sum_const, nsmul_eq_mul, ← mul_assoc,
    card_rat_le z r inj (y := y + 𝔸.vec 0 (finite x)) fun t k => by simpa [mem_box, add_assoc] using (mem_filter.1 k).imp_left (h t · |>.1)]

def farPt (N : ℕ) (t : Fin n → ℤ) : Fin n → 𝔸 := rat (frac N t + fun _ => (2 * N : ℚ))

theorem farPt_mem (z : N ≠ 0) {t} (h : t ∈ cube n (N * N)) (i) : (farPt N t i).1 ∈ Set.Icc (N : ℝ) (3 * N) := by
  have : |(t i / N : ℝ)| ≤ N := by grw [abs_div, mem_cube_iff.1 h i]; simp [z]
  rw [abs_le] at this; simp [farPt, frac_apply]; constructor <;> linarith

end Scalar

variable (n) [NeZero n]

def farMean : Mean (Fin n → 𝔸) :=
  have ne (N : ℕ) := cube_nonempty (n := n) (mul_self_nonneg (N : ℝ))
  { Le f s := ∀ u, ∀ c > s, ∀ᶠ N : ℕ in divisible, 𝔼 t ∈ cube n (N * N), f (u + farPt N t) ≤ c
    filter := cocompact _
    le_const _ _ _ l := .of_forall fun N => expect_le (ne N) fun _ _ => l.le
    le_of_const h := le_of_forall_gt_imp_ge_of_dense fun c l => by simpa [expect_const (ne _)] using h 0 c l
    le_mono h k u c l := by
      obtain ⟨Q, compact, k⟩ := mem_cocompact.1 k
      obtain ⟨B, b⟩ := compact.bddAbove_image (f := fun x => (x 0).1) (by fun_prop)
      obtain ⟨M, big⟩ := exists_nat_gt (B - (u 0).1)
      filter_upwards [h u c l, divisible_ne_zero, divisible_dvd M.succ_ne_zero] with N h z d
      refine (expect_le_expect fun t m => k fun q => ?_).trans h
      linarith [show (u 0).1 + (farPt N t 0).1 ≤ B from b ⟨_, q, rfl⟩, (farPt_mem z m 0).1, show (M : ℝ) < N from mod_cast Nat.le_of_dvd z.bot_lt d]
    le_add h k u c l := by
      obtain ⟨d, a, b⟩ := exists_between (lt_sub_iff_add_lt.2 l)
      filter_upwards [h u d a, k u (c - d) (by linarith)] with N a b
      rw [expect_add_distrib]; linarith
    le_mul h p u c l := by
      obtain ⟨d, a, b⟩ := ((continuous_const_mul _).tendsto _ |>.eventually_le_const l).exists_gt
      exact (h u d a).mono fun N k => by grw [← mul_expect, k, b]
    le_closed h u c l := have ⟨ε, p, l⟩ := exists_pos_add_of_lt' l; h _ (half_pos p) u c (by linarith) }

@[simp] theorem farMean_filter : (farMean n).filter = cocompact _ := rfl

variable {n}

theorem farMean_translate {f : (Fin n → 𝔸) → ℝ} {s : ℝ} (h : (farMean n).Le f s) (u) : (farMean n).Le (fun x => f (u + x)) s := fun w => by
  simpa only [add_assoc] using h (u + w)

theorem IsChebyshev.exists_farMean_le {C : ℝ} {h : Test (Fin n) ℝ → ℝ} (c : IsChebyshev C h) (z : N ≠ 0) : ∃ A, ∀ ψ : (Fin n → 𝔸) → Test (Fin n) ℝ,
    (∀ ξ x, |ψ ξ x| ≤ major N x ∧ ‖hat (ψ ξ) x‖ ≤ major N (ξ + x) + major N (ξ - x)) → (farMean n).Le (fun ξ => h (ψ ξ)) A := by
  obtain ⟨A, p, spread⟩ := spread_rat n z
  obtain ⟨B, q, bound⟩ := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.bound
  refine ⟨C * N ^ (n + 1) * (1 + 2 * A * (2 * (4 * B + 1)) ^ n), fun ψ le u d l => ?_⟩
  obtain ⟨L, big⟩ := exists_nat_gt ‖real u‖
  filter_upwards [divisible_ne_zero, divisible_dvd z, divisible_dvd L.succ_ne_zero, eventually_mem_lattice (finite u)] with M w dvd large fin
  have o : (1 : ℝ) ≤ M := mod_cast w.bot_lt
  have sp := spread (cube n (M * M)) _ u ((4 * B + 1) * M) M ((add_left_injective fun _ => (2 * M : ℚ)).comp (frac_injective w)) (by nlinarith) w dvd fun t m =>
    ⟨le_trans (b := B * ‖fun i => (farPt M t i).1 + (u i).1‖) (bound _) (by
      grw [(pi_norm_le_iff_of_nonneg (r := 3 * M + M) (by positivity)).2 fun i => norm_add_le_of_le (abs_le.2 ⟨by linarith [(farPt_mem w m i).1], (farPt_mem w m i).2⟩)
        ((abs_le_of_mem_box ⟨big.le, fin⟩ i).trans (mod_cast Nat.le_of_succ_le (Nat.le_of_dvd w.bot_lt large)))]; linarith),
      add_mem (ratToFinite_mem_iff.2 ⟨fun i => t i + 2 * M * M, funext fun i => by simp [frac_apply]; field⟩) fin⟩
  have := c.sum_le (cube n (M * M)) 1 (fun t => ψ (u + farPt M t)) z (by simp)
    (fun t _ x ne => by_contra fun m => ne (by simpa [major, m] using (le _ x).1)) ((sp.add sp.comp_neg).mono (fun x => by
      rw [← sum_add_distrib]; exact sum_le_sum fun t _ => by rw [Pi.one_apply, one_mul, add_comm u, ← sub_eq_add_neg]; exact (le _ x).2) le_rfl)
  simp only [Pi.one_apply, one_mul] at this
  have pC := c.nonneg
  grw [← l.le, expect_eq_sum_div_card, div_le_iff₀ (mod_cast (cube_nonempty (by positivity)).card_pos), this,
    sum_le_sum fun t _ => decay_le (c := 1) fun x => (le (u + farPt M t) x).1.trans (by rw [major]; split_ifs <;> simp [(weight_pos x).le]),
    show (4 * B + 1) * M * M ≤ 2 * (4 * B + 1) * ((M * M + 1) / 2) by linarith, mul_pow _ (_ / 2), le_card_cube (by positivity)]
  simp; linarith

end Grand
