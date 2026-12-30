import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.WideningPowers
import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.BezoutShortIntegers
import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.PrimeExchange

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Model Index Filter

variable {I : Index} {X : Primes}

theorem Index.K.Large.up {Q : I.K} (h : Q.Large) (m n : ℕ) (lt : m < n := by norm_num) : 100 * Q ^ m ≤ Q ^ n :=
  mod_cast h.mul_pow_le 100 lt

theorem Index.K.Large.down {Q : I.K} (h : Q.Large) (n m : ℕ) (lt : m < n := by norm_num) : 100 * Q⁻¹ ^ n ≤ Q⁻¹ ^ m := by
  have := h.pos
  rw [inv_pow, inv_pow]
  field_simp
  exact h.up m n lt

theorem Div.Within.large_bound {D : Div I X} {Q} (h : D.Within Q) : Q.Large :=
  let ⟨p, k⟩ := D.s.exists_mem; (h.large p k).mono (h.below p k)

theorem exists_flat (F : I.K → I.K → I.K) {w u t g n e : I.K} (ht : 0 ≤ t) (hg : 0 < g) (hn : 1 ≤ n)
    (h : ∀ w' ≥ w, ∀ v > u, F w' v ∈ Set.Icc 0 (n * e))
    (hF : ∀ d, Internal fun j : I.N => F (w + j.val * t) (u + (j.val + 1) * d) := by intro; fun_prop) :
    ∃ w' v v', w ≤ w' ∧ w' + t ≤ w + 2 * n * t ∧ u < v ∧ v < v' ∧ v' < u + g ∧ F w' v ≤ F (w' + t) v' + e := by
  obtain ⟨d, hd, rfl⟩ : ∃ d > 0, g = 3 * n * d := ⟨g / (3 * n), by positivity, by field_simp⟩
  have k (j : I.N) : w ≤ w + j.val * t ∧ u < u + (j.val + 1) * d := by constructor <;> nlinarith [j.val_nonneg]
  obtain ⟨j, lt, le⟩ := N.exists_small_fall n.ceil _ (K.ceil_pos (by positivity)) (hF d)
  have a := h _ (k 0).1 _ (k 0).2
  have b := h _ (k n.ceil).1 _ (k n.ceil).2
  have c := (N.val_add_one_le lt).trans_lt (K.ceil_lt_add_one (by positivity))
  have he : 0 ≤ e := nonneg_of_mul_nonneg_right (a.1.trans a.2) (by positivity)
  refine ⟨_, _, u + (j.val + 1 + 1) * d, (k j).1, by nlinarith, (k j).2, by linarith, by nlinarith, ?_⟩
  rw [N.val_add, N.val_one, add_one_mul _ t, ← add_assoc] at le
  exact sub_le_iff_le_add'.1 <| le_of_mul_le_mul_left (le.trans (by nlinarith [a.2, b.1, n.le_ceil])) (by linarith [n.le_ceil])

structure Pretheory.Thin (T : Pretheory I X) (D : Div I X) (Q w u : I.K) : Prop where
  within : D.Within Q
  logU_le : I.logU ≤ Q
  le_logCard : (Q ^ 2).log ≤ D.s.logCard
  logCard_le : D.s.logCard ≤ Q
  le_w : Q ≤ w
  le_u : 1 / 2 ≤ u
  u_le : u + 2 * Q⁻¹ ≤ 1
  h1_le : T.h1 D.B w u ≤ Q⁻¹ ^ 49

namespace Pretheory.Thin
variable {T : Theory I X} {D : Div I X} {Q w u w' v v' : I.K} (h : T.Thin D Q w u)
include h

theorem corank_le (hw : w ≤ w') (hv : u + Q⁻¹ ≤ v) (ξ) : T.corank D.B w' ξ v ≤ Q⁻¹ ^ 48 := by
  have := T.h1_anti_width (u := u) (h.within.below.mono h.le_w) hw (by linarith [h.le_u])
  refine le_of_mul_le_mul_left ?_ (inv_pos.2 h.within.large_bound.pos)
  linarith [T.h1_convex D.B w' ξ v u, T.h1_nonneg D.B w' v, h.h1_le, mul_le_mul_of_nonneg_right hv (T.corank_nonneg D.B w' ξ v)]

theorem exists_killer {p : I.P} (hp : p ∈ D.s) (hw : w + 1 ≤ w') (hv : u + 5 * Q⁻¹ ≤ v) (ξ) : ∃ N : I.Z, N ≠ 0 ∧ N.size < 1 ∧
    (T.marking₂ p none (ξ + K.log 2 - D.s.logCard)).gap (N • T.loc.β w') (T.hat (T.piece D.B (w' + 1) ξ v)) ≤ Q⁻¹ ^ 63 := by
  have hQ := h.within.large_bound
  have pos := hQ.pos
  have q := inv_pos.2 pos
  have Q2 := hQ.up 1 2
  have small := hQ.down 45 0
  obtain ⟨D', near, free, below⟩ := D.exists_near h.within.large h.within.below hp
  have many : (4 / Q⁻¹).log ≤ D.s.logCard := (K.log_le_log (by positivity) (by rw [div_inv_eq_mul]; linarith)).trans h.le_logCard
  obtain ⟨N, k⟩ := T.exists_kills (D := D') (μ := Q⁻¹ ^ 48) (b := Q⁻¹ ^ 45) (w₀ := w) hQ (D.good p hp) free (by positivity)
    ⟨by linarith [h.le_u], h.u_le⟩ (fun ξ => le_trans (by
      rw [← T.gap_piece, ← T.gap_piece]
      exact T.rk.gap_mono le_rfl (near.piece_le T (h.within.below.mono h.le_w) (below.mono h.le_w) q many (by linarith) ξ))
      (h.corank_le le_rfl le_rfl ξ)) (by grw [h.within.below p hp]; exact le_of_eq (by field_simp)) (by linarith [h.le_w, hQ.one_le])
  have c := below.logConductor_le (p := p) <| by
    rw [← near.logCard_eq]
    linarith [h.le_logCard, K.log_nonneg hQ.one_le,
      K.log_le_log (b := Q ^ 2) (add_pos I.large_logU.pos p.log_pos) (by linarith [h.logU_le, h.within.below p hp])]
  have n₀ : 0 < 2 * Q ^ 42 := by positivity
  have size : (2 * Q ^ 42).ceil.val * Q⁻¹ ^ 45 < 1 := by
    rw [inv_pow, mul_inv_lt_iff₀ (by positivity)]
    linarith [K.ceil_lt_add_one n₀.le, hQ.up 42 45, hQ.up 0 45]
  refine ⟨N.npow (2 * Q ^ 42).ceil, Z.npow_ne_zero k.ne_zero _, lt_of_le_of_lt (by rw [Z.size_npow]; gcongr; exacts [by simp, k.size_le]) size,
    T.gap_npow_le (u := u + 4 * Q⁻¹) (δ := ξ - 42 * Q.log - D.s.logCard) (K.ceil_pos n₀) k.size_le (by linarith) (by linarith) ?_
      fun w₁ u₁ hw₁ _ hu₁ _ => ?_⟩
  · have := K.log_le_log n₀ (K.le_ceil _)
    rw [K.log_mul two_pos (by positivity), K.log_pow pos] at this
    push_cast at this
    linarith
  have b : 0 < Q⁻¹ ^ 45 := by positivity
  have wide : Q ≤ w₁ + Q⁻¹ ^ 45 := by linarith [h.le_w]
  refine le_trans (Rank.gap_mono _ (by rw [add_sub_cancel_right]) (T.hat_mono (near.symm.piece_le T (below.mono wide)
    (h.within.below.mono wide) q (near.logCard_eq ▸ many) (by linarith) ξ)))
    ((k.whole (w := w₁ + Q⁻¹ ^ 45) (ε := Q⁻¹ ^ 18) (by linarith) le_rfl (by positivity) ?_).trans_eq (by ring))
  rw [← near.logCard_eq, K.log_mul two_pos pos] at c
  rw [K.log_div p.log_pos (by positivity), K.log_pow pos, K.log_pow q, K.log_inv]
  push_cast
  linarith [K.log_nonneg (h.within.large p hp).one_le, K.log_le_log two_pos (hQ.ofNat_le 2)]

theorem reward_le (hw : w + 1 ≤ w') (hv : u + 5 * Q⁻¹ ≤ v) (lt : v < v') (ξ) :
    T.reward D.s 1 (w' + 1) (ξ - D.s.logCard) (T.piece D.B (w' + 1) ξ v') -
      T.reward D.s 1 (w' + 1) (ξ + K.log 2 - D.s.logCard) (T.piece D.B (w' + 1) ξ v') ≤
      Q⁻¹ ^ 63 + T.corank D.B w' ξ v - T.corank D.B (w' + 1) ξ v' := by
  rw [reward, reward, ← D.s.family.mean_sub]
  refine D.s.family.mean_le fun p hp => ?_
  rw [PrimeSet.mem_family] at hp
  obtain ⟨N, ne, size, kill⟩ := h.exists_killer hp hw (hv.trans lt.le) ξ
  have one := p.size_ofSize zero_le_one
  have hQ : (p.pow 1).size ≤ Q := by simpa [P.size_pow] using h.within.below p hp
  have := h.le_w
  have a := (T.marking₂ p none (ξ - D.s.logCard)).coker_le_of_le (w := w') (p.pow_ne_zero 1) (by linarith) (T.hat_le_β (T.piece_le_β D ..))
    (T.hat_mono (T.piece_mono D.B ξ (lt_add_one w').le lt))
  have b := (T.marking₂ p none (ξ - D.s.logCard)).coker_le_gap (p.pow_ne_zero 1) ((p.isPow_pow 1).isCoprime (p.not_dvd_rest ne)) hQ
    (T.hat_le_β (T.piece_le_β D w' ξ v))
  have c := T.image_mono p none (p.rest N • T.loc.β Q) (δ := ξ - D.s.logCard) (δ' := ξ + K.log 2 - D.s.logCard) (T.piece D.B w' ξ v)
    (by linarith [K.log_pos (I := I) one_lt_two])
  have d := (T.marking₂ p none (ξ + K.log 2 - D.s.logCard)).gap_rest_le (t := Q) (w₁ := w') (p.ofSize_ne_zero 1)
    ((p.isPow_part N).dvd_of_size_lt (p.isPow_ofSize 1) (by linarith [p.size_part_add ne, (p.rest N).size_nonneg])) ne (by linarith)
    (T.smul_hat_le (T.smul_piece_le D.B (t := w') ξ le_rfl lt))
  have e := (T.marking₂ p none (ξ + K.log 2 - D.s.logCard)).coker_le_of_dvd (w' + 1) (T.hat (T.piece D.B (w' + 1) ξ v'))
    ((p.isPow_ofSize 1).dvd_of_size_lt (p.isPow_pow 1) (by linarith [p.size_pow zero_le_one, (h.within.large p hp).ofNat_le 2])) (by simp)
  rw [one, T.gap_hat_piece, T.gap_hat_piece] at d
  linarith [(Rank.gap_mono _ (Noise.smul_mono (T.loc.β_mono (w := Q + 1) (by linarith))) le_rfl).trans kill]

theorem gap_le (hw : w + 1 ≤ w') (hv : u + 5 * Q⁻¹ ≤ v) (ξ) :
    T.rk.gap (T.piece D.B w' ξ v) (T.piece D.B (w' + 2 * Q ^ 15) (ξ + K.log 2) (v + 2 * Q⁻¹ ^ 3)) ≤ 2 * Q⁻¹ ^ 60 := by
  have hQ := h.within.large_bound
  have pos := hQ.pos
  have g : 0 < Q⁻¹ ^ 3 := by positivity
  obtain ⟨w₁, v₁, v₂, a₁, a₂, a₃, a₄, a₅, flat⟩ := exists_flat (T.corank D.B · ξ ·) (w := w') (u := v) (e := Q⁻¹ ^ 63) zero_le_one g
    (hQ.pow (n := 15) (by simp)).one_le fun _ _ _ _ => ⟨T.corank_nonneg ..,
      (h.corank_le (by linarith) (by linarith [inv_pos.2 pos]) ξ).trans_eq (by field_simp)⟩
  refine (T.rk.gap_mono (T.piece_mono D.B (t' := w₁ + 1) ξ (by linarith) (a₃.trans a₄))
    (T.piece_mono D.B (t := w₁ + 1) (u := v₂ + Q⁻¹ ^ 3) _ (by linarith) (by linarith))).trans (le_of_mul_le_mul_left ?_ g)
  have s := T.stable D.B v₂ (Q⁻¹ ^ 3) (T.piece_le ..)
    ((T.ht_piece D.B (w₁ + 1) ξ v₂).raise (le_add_of_nonneg_right (K.log_pos one_lt_two).le))
  have e (ξ') := T.gain_eq_reward D.good ξ' zero_le_one (fun p k => by linarith [h.within.below p k, h.le_w]) (T.piece_le_β D (w₁ + 1) ξ v₂)
  rw [height, e, e] at s
  linarith [h.reward_le (hw.trans a₁) (hv.trans a₃.le) a₄ ξ]

theorem reward_deep {δ} (hδ : I.logU ≤ δ) (hv : u ≤ v) : T.reward D.s 1 (w + Q ^ 6) δ (T.piece D.B (w + Q ^ 6) 0 v) ≤ Q⁻¹ ^ 54 * 4 := by
  refine D.s.family.mean_le fun p hp => ?_
  have hQ := h.within.large_bound
  have pos := hQ.pos
  have half := h.le_u.trans hv
  have v₀ : 0 < v := by linarith
  have size : (p.pow 1).size ≤ Q := by simpa [P.size_pow] using h.within.below p (by simpa using hp)
  have wide : w ≤ w + Q ^ 6 - (p.pow 1).size := by linarith [hQ.up 1 6]
  have e := (Typical.β (w + Q ^ 6)).mean_gap (((Typical.β (w + Q ^ 6 - (p.pow 1).size)).smul (p.pow 1)).sup
    (Ht.typical (s := .single p) (δ := δ) ((T.ht_piece D.B (w + Q ^ 6) 0 v).vanish (by simpa)))) none
  rw [PrimeSet.mean_single] at e
  refine e.trans_le <| (T.bezout (h.within.below.mono (h.le_w.trans wide)) (p.pow_ne_zero 1) (by simp) v₀
    ((K.log_le_log (by positivity) (by rw [div_le_iff₀ v₀]; nlinarith only [half, hQ.up 0 2])).trans h.le_logCard) 0).trans <|
    mul_le_mul (le_of_mul_le_mul_left ?_ (pow_pos pos 6)) (by rw [div_le_iff₀ v₀]; linarith) (by positivity) (by positivity)
  have := T.h1_sub_le (h.within.below.mono h.le_w) wide (sub_le_self _ (Z.size_nonneg _)) v
  rw [add_sub_cancel_left, sub_sub_cancel] at this
  exact this.trans ((mul_le_mul size ((T.h1_anti _ _ hv).trans h.h1_le) (T.h1_nonneg ..) pos.le).trans_eq (by field_simp))

theorem h1_lt : T.h1 D.B (w + Q ^ 17) (u + 6 * Q⁻¹) < Q⁻¹ ^ 50 := by
  have hQ := h.within.large_bound
  have pos := hQ.pos
  have q := inv_pos.2 pos
  have Q6 := hQ.up 0 6
  have := h.le_u
  obtain ⟨n, n₀, n₁⟩ : ∃ n : I.N, 4 * Q ≤ n.val ∧ n.val ≤ 5 * Q :=
    ⟨_, K.le_ceil _, by linarith [K.ceil_lt_add_one (a := 4 * Q) (by positivity), hQ.one_le]⟩
  have k (j : I.N) : 0 ≤ j.val * (2 * Q ^ 15) ∧ 0 ≤ j.val * (2 * Q⁻¹ ^ 3) := by have := j.val_nonneg; constructor <;> positivity
  have chain := (T.rk.gap_chain n fun j =>
    T.piece D.B (w + Q ^ 6 + j.val * (2 * Q ^ 15)) (j.val * K.log 2) (u + 5 * Q⁻¹ + j.val * (2 * Q⁻¹ ^ 3))).trans <|
    n.sum_le (a := 2 * Q⁻¹ ^ 60) fun j _ => by
      simp only [N.val_add, N.val_one, add_one_mul, ← add_assoc]
      exact h.gap_le (by linarith [k j]) (by linarith [k j]) _
  simp only [N.val_zero, zero_mul, add_zero] at chain
  have m (j : ℕ) : n.val * (2 * Q⁻¹ ^ (j + 1)) ≤ 10 * Q⁻¹ ^ j := by grw [n₁, pow_succ]; exact le_of_eq (by field_simp; norm_num)
  have hw : n.val * (2 * Q ^ 15) ≤ 10 * Q ^ 16 := by grw [n₁]; linarith
  have hv := m 2
  obtain ⟨t₀, g₀⟩ := k n
  generalize n.val * (2 * Q ^ 15) = t at *
  generalize n.val * (2 * Q⁻¹ ^ 3) = g at *
  have below := h.within.below.mono (m' := w + Q ^ 6) (by linarith [h.le_w])
  have below' := below.mono (le_add_of_nonneg_right t₀)
  have v₀ : 0 ≤ u + 5 * Q⁻¹ + g := by linarith
  refine ((T.h1_anti _ _ (by linarith [hQ.down 2 1])).trans
    (T.h1_anti_width below' (by linarith [hQ.up 6 17, hQ.up 16 17]) v₀)).trans_lt ?_
  have a := h.reward_deep (δ := n.val * K.log 2 - D.s.logCard) (v := u + 5 * Q⁻¹)
    (by nlinarith only [K.one_sub_inv_le_log (I := I) two_pos, n₀, pos, h.logU_le, h.logCard_le]) (by linarith)
  have b := (T.reward_anti _ below ((T.piece_le_β ..).trans (T.gen.β_mono (le_add_of_nonneg_right t₀))) le_rfl).trans a
  have c := (T.reward_le_add ..).trans (add_le_add b chain)
  rw [T.h1_eq_reward below' (n.val * K.log 2), sub_sub]
  refine (sub_le_self _ (add_nonneg (T.height_nonneg ..) (mul_nonneg v₀ (T.corank_nonneg ..)))).trans_lt ?_
  linarith [m 59, hQ.down 59 50, hQ.down 54 50, pow_pos q 50]

end Pretheory.Thin
end FiniteCoverTheory.DivisibilityMarkings
