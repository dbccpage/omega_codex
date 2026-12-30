import Mathlib

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas.ShortPathIntegralLemmas
open PowerSeries
def PathNormedRingCondition (l : ℕ) (K : Type) [NormedCommRing K] : Prop := (IsUltrametricDist K ∧ CompleteSpace K ∧ ‖(1 : K)‖ ≤ 1) ∧ IsUnit (l : K) ∧ ∀ x : K, ‖l * x‖ = ‖x‖ / l
def PathAdditiveMapCondition {K : Type} [NormedCommRing K] (d : K →+ K) : Prop := Continuous d ∧ ∀ x y, d (x * y) = x * d y + y * d x
variable {l : ℕ} {K : Type} [NormedCommRing K] {ξ : K} {F G : K⟦X⟧} {d : K →+ K}
def Bd (F : K⟦X⟧) : Prop := ∃ M, ∀ n, ‖coeff n F‖ ≤ M
def nu (K : Type) [CommRing K] (n : ℕ) : K := Ring.inverse ((n + 1 : ℕ) : K)
def ev (ξ : K) (F : K⟦X⟧) : K := ∑' n, coeff n F * ξ ^ n
def pi (ξ : K) (F : K⟦X⟧) : K := ∑' n, coeff n F * (nu K n * ξ ^ (n + 1))
def dc (d : K →+ K) : K⟦X⟧ →+ K⟦X⟧ := .mk' (fun F => mk fun n => d (coeff n F)) fun _ _ => by ext; simp
theorem d_nat (h : PathAdditiveMapCondition d) (n : ℕ) : d n = 0 := by rw [← nsmul_one, map_nsmul, show d 1 = 0 by simpa using h.2 1 1, smul_zero]
theorem d_pow (h : PathAdditiveMapCondition d) (n : ℕ) : d (ξ ^ (n + 1)) = (n + 1 : ℕ) * ξ ^ n * d ξ := by
  induction n with
  | zero => simp
  | succ n i => rw [pow_succ, h.2, i]; push_cast; ring
theorem coeffDerivation_mul₄ (h : PathAdditiveMapCondition d) (F G : K⟦X⟧) : dc d (F * G) = F * dc d G + G * dc d F := by
  ext n
  rw [mul_comm G]
  simp only [dc, AddMonoidHom.mk'_apply, coeff_mk, map_add, coeff_mul, map_sum, h.2, Finset.sum_add_distrib, mul_comm (coeff _ G)]
theorem coeffDerivation_C₃ (a : K) : dc d (C a) = C (d a) := by ext n; simp only [dc, AddMonoidHom.mk'_apply, coeff_mk, coeff_C]; split_ifs <;> simp
theorem dc_X_eq_zero (h : PathAdditiveMapCondition d) : dc d X = 0 := by ext n; simp only [dc, AddMonoidHom.mk'_apply, coeff_mk, coeff_X]; split_ifs <;> simp [show d 1 = 0 by simpa using d_nat h 1]
theorem b_C (a : K) : Bd (C a) := ⟨‖a‖, fun n => by rw [coeff_C]; split_ifs <;> simp⟩
theorem b_X : Bd (X : K⟦X⟧) := ⟨‖(1 : K)‖, fun n => by rw [coeff_X]; split_ifs <;> simp⟩
theorem b_add (a : Bd F) (b : Bd G) : Bd (F + G) := a.elim fun _ u => b.elim fun _ v => ⟨_, fun n => (map_add (coeff n) F G).symm ▸ norm_add_le_of_le (u n) (v n)⟩
theorem ev_C (a : K) : ev ξ (C a) = a := (tsum_eq_single 0 fun n o => by simp [coeff_C, o]).trans (by simp)
theorem ev_X : ev ξ X = ξ := (tsum_eq_single 1 fun n o => by simp [coeff_X, o]).trans (by simp)
variable (q : PathNormedRingCondition l K)
include q
def ob : Subring K := have := q.1.1; ⟨⟨⟨⟨{x | ‖x‖ ≤ 1}, fun a b => (norm_mul_le ..).trans (mul_le_one₀ a (norm_nonneg _) b)⟩, q.1.2.2⟩, fun a b => (IsUltrametricDist.norm_add_le_max ..).trans (max_le a b), norm_zero.trans_le zero_le_one⟩, fun a => (norm_neg _).trans_le a⟩
theorem n_pow (n : ℕ) : ‖ξ ^ n‖ ≤ ‖ξ‖ ^ n := n.rec (by simpa using q.1.2.2) fun n i => by rw [pow_succ, pow_succ]; exact (norm_mul_le ..).trans (by gcongr)
theorem b_mul (a : Bd F) (b : Bd G) : Bd (F * G) := a.elim fun M u => b.elim fun N v => ⟨M * N, fun n => by
  have := q.1.1
  have m := (norm_nonneg _).trans (u 0)
  rw [coeff_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg m ((norm_nonneg _).trans (v 0))) fun i _ => (norm_mul_le ..).trans (mul_le_mul (u _) (v _) (norm_nonneg _) m)⟩
theorem b_d (a : Bd F) : Bd (PowerSeries.derivative (R := K) F) := a.imp fun _ u n => by
  rw [coeff_derivative]; exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (add_mem (natCast_mem (ob q) n) (one_mem _))).trans (u _))
theorem un {a b : K} (h : ‖a * b - 1‖ < 1) (m : ‖b‖ ≤ 1) : ∃ c, ‖c‖ ≤ 1 ∧ a * c = 1 := by
  have := q.1.1
  have := q.1.2.1
  rw [← norm_neg] at h
  exact ⟨b * _, (ob q).mul_mem m (IsUltrametricDist.norm_tsum_le_of_forall_le fun n => (ob q).pow_mem h.le n), by simpa [mul_assoc] using mul_neg_geom_series _ h⟩
variable (p : l.Prime)
include p
theorem exists_norm_le_one_mul_eq_one_of_not_dvd {m : ℕ} (h : ¬ l ∣ m) : ∃ c : K, ‖c‖ ≤ 1 ∧ m * c = 1 := by
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 (p.coprime_iff_not_dvd.2 h)
  refine un q (b := b) ?_ (intCast_mem (ob q) b)
  rw [show (m * b - 1 : K) = l * (-a : ℤ) by have := congrArg (Int.cast : ℤ → K) e; push_cast at this ⊢; linear_combination this, q.2.2, div_lt_one (Nat.cast_pos.2 p.pos)]
  exact lt_of_le_of_lt (intCast_mem (ob q) _) (Nat.one_lt_cast.2 p.one_lt)
theorem nu_s (n : ℕ) : (n + 1 : ℕ) * nu K n = 1 ∧ ‖nu K n‖ ≤ (n + 1 : ℕ) := by
  obtain ⟨e, m, a, b⟩ := Nat.exists_eq_pow_mul_and_not_dvd n.succ_ne_zero l p.ne_one
  obtain ⟨c, u, v⟩ := exists_norm_le_one_mul_eq_one_of_not_dvd q p a
  obtain ⟨i, w⟩ := q.2.1.exists_right_inv
  have j : ‖i‖ ≤ l := (div_le_one (Nat.cast_pos.2 p.pos)).1 ((q.2.2 i).ge.trans (w ▸ q.1.2.2))
  have t : ((n + 1 : ℕ) : K) * (i ^ e * c) = 1 := by rw [show n + 1 = _ from b, Nat.cast_mul, Nat.cast_pow, mul_mul_mul_comm, ← mul_pow, w, v, one_pow, mul_one]
  have s := Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ t)
  refine ⟨s, ?_⟩
  rw [show nu K n = i ^ e * c from (IsUnit.of_mul_eq_one _ t).mul_left_cancel (s.trans t.symm)]
  refine (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) u).trans ((n_pow q e).trans ((pow_le_pow_left₀ (norm_nonneg _) j e).trans ?_)))
  exact_mod_cast Nat.le_of_dvd n.succ_pos (Dvd.intro _ b.symm)
variable (x : ‖ξ‖ < 1)
include x
omit p in
theorem s_ev (a : Bd F) : Summable fun n => ‖coeff n F * ξ ^ n‖ := a.elim fun M u => .of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => (norm_mul_le ..).trans (mul_le_mul (u n) (n_pow q n) (norm_nonneg _) ((norm_nonneg _).trans (u 0))))
  ((summable_geometric_of_lt_one (norm_nonneg _) x).mul_left M)
theorem s_pi (a : Bd F) : Summable fun n => coeff n F * (nu K n * ξ ^ (n + 1)) := by
  obtain ⟨M, u⟩ := a
  have := q.1.2.1
  have s : Summable fun n : ℕ => (n : ℝ) ^ 1 * ‖ξ‖ ^ n := summable_pow_mul_geometric_of_norm_lt_one 1 ((norm_norm ξ).trans_lt x)
  refine .of_norm_bounded (((summable_nat_add_iff 1).2 s).mul_left M) fun n => (norm_mul_le ..).trans (mul_le_mul (u n) ((norm_mul_le ..).trans ?_) (norm_nonneg _) ((norm_nonneg _).trans (u 0)))
  rw [pow_one]
  exact mul_le_mul (nu_s q p n).2 (n_pow q _) (norm_nonneg _) (Nat.cast_nonneg _)
omit p in
theorem ev_r (a : Bd F) (b : Bd G) : ev ξ (F + G) = ev ξ F + ev ξ G ∧ ev ξ (F * G) = ev ξ F * ev ξ G := have := q.1.2.1
  ⟨by simpa only [ev, map_add, add_mul] using (s_ev q x a).of_norm.tsum_add (s_ev q x b).of_norm, .symm ((tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (s_ev q x a) (s_ev q x b)).trans (tsum_congr fun n => by
    rw [coeff_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun i m => by rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 m]; ring))⟩
theorem pi_l (a : Bd F) (b : Bd G) (c e : K) : pi ξ (C c * F + C e * G) = c * pi ξ F + e * pi ξ G := by
  simpa only [pi, map_add, coeff_C_mul, add_mul, mul_assoc] using (((s_pi q p x a).hasSum.mul_left c).add ((s_pi q p x b).hasSum.mul_left e)).tsum_eq
theorem pi_d (a : Bd F) : pi ξ (PowerSeries.derivative (R := K) F) = ev ξ F - constantCoeff F := by
  have := q.1.2.1
  rw [ev, (s_ev q x a).of_norm.tsum_eq_zero_add, pow_zero, mul_one, coeff_zero_eq_constantCoeff, add_sub_cancel_left]
  exact tsum_congr fun n => by rw [coeff_derivative]; have := (nu_s q p n).1; push_cast at this; linear_combination coeff (n + 1) F * ξ ^ (n + 1) * this
theorem d_pi (h : PathAdditiveMapCondition d) (a : Bd F) (b : Bd (dc d F)) : d (pi ξ F) = pi ξ (dc d F) + ev ξ F * d ξ := by
  have := q.1.2.1
  refine ((s_pi q p x a).hasSum.map d h.1).unique (HasSum.congr_fun ((s_pi q p x b).hasSum.add ((s_ev q x a).of_norm.hasSum.mul_right (d ξ))) fun n => ?_)
  have s := (nu_s q p n).1
  have t := congrArg d s
  rw [h.2, d_nat h, show d 1 = 0 by simpa using d_nat h 1] at t
  simp only [Function.comp, h.2, d_pow h, dc, AddMonoidHom.mk'_apply, coeff_mk]
  linear_combination coeff n F * ξ ^ n * d ξ * s + coeff n F * ξ ^ (n + 1) * (nu K n * t - d (nu K n) * s)
end ProPGrothendieck.ProPGrothendieckLemmas.ShortPathIntegralLemmas
