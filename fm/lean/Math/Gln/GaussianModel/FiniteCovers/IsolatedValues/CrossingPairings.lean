import Gln.GaussianModel.FiniteCovers.IsolatedValues.CrossingWords
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Lemmas
import Gln.GaussianModel.FiniteCovers.Entropy.Defs

noncomputable section
namespace FiniteCoverTheory.Isolation
open GaussianFoundations GaussianFoundations.Flag Entropy Set Real

variable {L : Lin} [World L] {C : Constants L} {G : Gauss C} {Ω : Type} [Fintype Ω] {α β γ : Type*}

theorem neg_meanOn_le (M : Model G Ω) (k : Ω → α) (w : Ω → β) (t : ℝ) : -pair (M.neg w) (ind (M.flag k t)) ≤ √(given k w) := by
  have a := meanOn_of_joint (M.joint_flag_neg (k := k) (k' := fun x => (k x, w x)) fun _ _ e => (Prod.ext_iff.1 e).1) (by simp) t
  have b := (le_abs_self _).trans (abs_pair_sub_le (M.neg fun x => (k x, w x)) (M.neg w) (ind (M.flag k t)))
  rw [pair_ind, a, zero_sub, Model.d2_neg, d2_comm, M.d2_flag_of_factors (k := w) (k' := fun x => (k x, w x)) fun _ _ e => (Prod.ext_iff.1 e).2,
    given_congr (k' := k) (c' := w) (by simp +contextual) (by simp)] at b
  exact b.trans (mul_le_of_le_one_right (sqrt_nonneg _) (by simpa using rk_le_one _))

theorem d2_turn_le (M : Model G Ω) {k : Ω → α} {k' : Ω → γ} (w : Ω → β) (h : k'.FactorsThrough k) :
    d2 (M.flag k + M.neg w) (M.flag k') ^ 2 ≤ ent k - ent k' + given id w - 2 * given k w + 2 * √(ent k' * given k' w) := by
  have a := le_pair_add_right (M.flag k') (M.flag k) (M.neg w)
  have b := M.pair_flag_le k w
  rw [M.pair_flag_of_factors h] at a
  rw [d2_sq, Flag.norm_add_sq, Flag.pair_comm (_ + _), M.pair_flag_neg, M.norm_flag, M.norm_flag, M.norm_neg, sq_sqrt (ent_nonneg _), sq_sqrt (ent_nonneg _),
    sq_sqrt (given_nonneg ..)]
  rw [info] at b
  linarith [M.le_pair_flag_neg k' w]

variable {D n b : ℕ} {k k' : ReadingData} {u : Push} {c v : Fin D → ℝ} {κ g : ℝ}

structure Turns (k k' : ReadingData) (u : Push) (n : ℕ) (η g : ℝ) : Prop where
  full : k'.cap = 0 ∨ k'.Full n η
  determines : k'.read.FactorsThrough k.read
  entropy : u.entropy = k.cap - k'.cap
  small (x) : |u.u x| ≤ 2 ^ (n / 2 : ℝ)
  audible : k.Audible η u g
  silent : k'.Silent η (range u.u) g

theorem error_le (p : 0 < b) (l : b ^ 64 ≤ 2 ^ n) (q : 0 < κ) {x : ℝ} (h : x ≤ κ) :
    10000 * (toleranceBound b * κ + x * 2 ^ (-(n / 8 : ℝ))) ≤ (150 / b ^ 4) ^ 2 * (κ / log 2) := by
  have a : (2 : ℝ) ^ (-(n / 8 : ℝ)) ≤ toleranceBound b := by
    rw [rpow_neg two_pos.le, toleranceBound]
    refine inv_anti₀ (by positivity) (le_of_pow_le_pow_left₀ (n := 8) (by simp) (by positivity) ?_)
    rw [← pow_mul, ← rpow_mul_natCast two_pos.le]; norm_num; exact_mod_cast l
  have e : κ ≤ κ / log 2 := le_div_self q.le (by positivity) (by linarith [log_two_lt_d9])
  calc _ ≤ 11250 * (toleranceBound b * κ + κ * toleranceBound b) := by have := tolerance_pos₂ p; nlinarith [mul_le_mul h a (by positivity) q.le, mul_pos this q]
    _ = (150 / b ^ 4) ^ 2 * κ := by rw [toleranceBound]; ring
    _ ≤ _ := by gcongr

variable (M : Model G (Box D n × u.κ)) (x : Crosses n c v g) (p : 0 < b) (l : b ^ 64 ≤ 2 ^ n) (q : 0 < κ) (le : k.cap ≤ κ) (tame : k.Tame n)
include x p l q le tame

theorem ReadingData.Silent.meanOn_le (h : k.Silent (toleranceBound b * κ) (range u.u) g) (small : ∀ x, |u.u x| ≤ 2 ^ (n / 2 : ℝ)) (t : ℝ) :
    -((√(κ / log 2))⁻¹ • M.neg (u.var v)).meanOn (((√(κ / log 2))⁻¹ • (M.restrict .fst).flag (k.var c)) t) ≤ 150 / b ^ 4 := by
  have s : 0 < √(κ / log 2) := by positivity
  rw [Flag.smul_apply _ (inv_pos.2 s), ← pair_ind, pair_smul_left _ _ (inv_pos.2 s).le, ← mul_neg, inv_mul_le_iff₀' s, Model.flag_restrict]
  refine (neg_meanOn_le ..).trans ((sqrt_le_sqrt ((h.given_le tame x small).trans (error_le p l q le))).trans_eq ?_)
  rw [sqrt_mul (by positivity), sqrt_sq (by positivity)]

theorem Turns.d2_le (h : Turns k k' u n (toleranceBound b * κ) g) (le' : k'.cap ≤ κ) (tame' : k'.Tame n) :
    d2 ((√(κ / log 2))⁻¹ • (M.restrict .fst).flag (k.var c) + (√(κ / log 2))⁻¹ • M.neg (u.var v))
      ((√(κ / log 2))⁻¹ • (M.restrict .fst).flag (k'.var c)) ≤ 280 / b ^ 2 := by
  have U : 0 < κ / log 2 := by positivity
  have s := sqrt_pos.2 U
  rw [← Flag.smul_add _ _ (inv_pos.2 s).le, d2_smul _ _ (inv_pos.2 s).le, inv_mul_le_iff₀' s, Model.flag_restrict, Model.flag_restrict]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((d2_turn_le M (k := fun x => k.var c x.1) (k' := fun x => k'.var c x.1) _
    fun _ _ e => h.determines e).trans ?_)
  have a : ent (fun x : Box D n × u.κ => k.var c x.1) ≤ k.cap / log 2 := k.ent_le _
  have a' : (k'.cap - toleranceBound b * κ) / log 2 ≤ ent fun x : Box D n × u.κ => k'.var c x.1 := by
    rcases h.full with e | f
    · exact le_trans (div_nonpos_of_nonpos_of_nonneg (by linarith [mul_pos (tolerance_pos₂ p) q]) (by positivity)) (ent_nonneg _)
    · exact (f.le_ent x.sized).trans (uniform_fst.ent_eq _).ge
  have r : √(ent (fun x : Box D n × u.κ => k'.var c x.1) * given (fun x : Box D n × u.κ => k'.var c x.1) (u.var v)) ≤ 150 / b ^ 4 * (κ / log 2) := by
    refine sqrt_le_iff.2 ⟨by positivity, (mul_le_mul ((k'.ent_le _).trans (div_le_div_of_nonneg_right le' (by positivity)))
      ((h.silent.given_le tame' x h.small).trans (error_le p l q le')) (given_nonneg ..) U.le).trans_eq (by ring)⟩
  have o : (1 : ℝ) ≤ b := by exact_mod_cast p
  have t : toleranceBound b * (κ / log 2) ≤ ((b : ℝ) ^ 4)⁻¹ * (κ / log 2) :=
    mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ o (by simp))) U.le
  have e := error_le p l q le
  have d := h.audible.le_given tame x h.small
  have z : 0 ≤ ((b : ℝ) ^ 4)⁻¹ * (κ / log 2) := by positivity
  rw [mul_pow, sq_sqrt U.le, u.given_id]
  rw [h.entropy] at d ⊢
  unfold toleranceBound at t e d a'
  linear_combination a + a' + 2 * d + 2 * e + 2 * r + 45001 * t + 33099 * z

end FiniteCoverTheory.Isolation
