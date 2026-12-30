import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFieldSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Inertia

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
variable {p : ℕ} [hp : Fact p.Prime]
theorem norm_pow_sub_one_and_geom_sum_le {w : Qb p} (h : ‖w - 1‖ ≤ 1) (k : ℕ) : ‖w ^ k - 1‖ ≤ ‖w - 1‖ ∧ ‖∑ i ∈ Finset.range k, w ^ i - k‖ ≤ ‖w - 1‖ := by
  have a : ∀ {x y : Qb p} {c}, ‖x‖ ≤ c → ‖y‖ ≤ c → ‖x + y‖ ≤ c := fun u v => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le u v)
  induction k with
  | zero => simp
  | succ k i =>
    refine ⟨?_, by rw [Finset.sum_range_succ, Nat.cast_succ, add_sub_add_comm]; exact a i.2 i.1⟩
    rw [show w ^ (k + 1) - 1 = (w - 1) * (w ^ k - 1) + (w ^ k - 1 + (w - 1)) by ring]
    exact a ((norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _) (i.1.trans h))) (a i.1 le_rfl)
theorem norm_natCast_p_lt_one : ‖(p : Qb p)‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one
theorem eq_one_of_norm_sub_one_lt_norm_prime (n : ℕ) : ∀ {w : Qb p}, w ^ p ^ n = 1 → ‖w - 1‖ < ‖(p : Qb p)‖ → w = 1 := by
  induction n with
  | zero => intro w h _; simpa using h
  | succ n i =>
    intro w h o
    obtain ⟨a, b⟩ := norm_pow_sub_one_and_geom_sum_le (o.trans norm_natCast_p_lt_one).le p
    have := geom_sum_mul w p
    rw [i (by rw [← pow_mul, ← pow_succ', h]) (a.trans_lt o), sub_self] at this
    refine sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left fun e => ?_)
    rw [e, zero_sub, norm_neg] at b
    exact o.not_ge b
theorem exists_bound_order_fixed_pow_roots_of_unity {H : Subgroup (G0 p)} {π : Qb p} (u : IsUniformizerOfFixedField H π) : ∃ m, ∀ z n, IsFixedBySubgroup₅ H z → z ^ p ^ n = 1 → z ^ p ^ m = 1 := by
  obtain ⟨-, u0, u1, u2⟩ := u
  have c := norm_pos_iff.2 u0
  have d : ∀ x, IsFixedBySubgroup₅ H x → ‖x‖ < 1 → ‖x‖ ≤ ‖π‖ := fun x a b => by
    obtain rfl | x0 := eq_or_ne x 0
    · simp
    obtain ⟨k, e⟩ := u2 x x0 a
    rw [e, zpow_lt_one_iff_right_of_lt_one₀ c u1] at b
    exact e.trans_le ((zpow_le_zpow_right_of_le_one₀ c u1.le b).trans_eq (zpow_one _))
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.out.ne_zero : (p : Qb p) ≠ 0)) u1
  refine ⟨m, fun z n f e => eq_one_of_norm_sub_one_lt_norm_prime n (by rw [pow_right_comm, e, one_pow]) (lt_of_le_of_lt ?_ hm)⟩
  have r : ‖z - 1‖ < 1 := norm_sub_one_lt_one_of_pow_prime_pow_eq_one₁₀ e
  have s := d _ (fun g o => by rw [map_sub, map_one, f g o]) r
  clear hm
  induction m with
  | zero => simpa using r.le
  | succ m i =>
    have a := (norm_pow_sub_one_and_geom_sum_le r.le (p ^ m)).1
    rw [pow_succ, pow_mul, ← mul_geom_sum, norm_mul, pow_succ]
    refine mul_le_mul i ?_ (norm_nonneg _) (pow_nonneg c.le _)
    rw [← sub_add_cancel (∑ _ ∈ _, _) (p : Qb p)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((norm_pow_sub_one_and_geom_sum_le (a.trans r.le) p).2.trans (a.trans s)) (d _ (fun g _ => map_natCast g p) norm_natCast_p_lt_one))
theorem inertia_fixed_primePower_roots_bounded (l2 : L2) : ForAllOpenLocalGaloisSubgroups fun p _ G => ∃ m, ∀ z n, IsFixedBySubgroup₅ (G ⊓ PadicInertiaSubgroup₂ p) z → z ^ p ^ n = 1 → z ^ p ^ m = 1 := fun p _ G o =>
  let ⟨_, _, u⟩ := l2 p G o
  exists_bound_order_fixed_pow_roots_of_unity u
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
