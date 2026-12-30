import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part09

noncomputable section
namespace ProPGrothendieck.CurveTowers.O
open Filter AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Finset IsUltrametricDist
variable {p : ℕ} [hp : Fact p.Prime] {x y S c : ℂ_[p]} {ε : ℝ}
theorem padicComplex_norm_prime_pos₂ : 0 < ‖(p : ℂ_[p])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.out.ne_zero)
theorem padicComplex_norm_prime_lt_one₆ : ‖(p : ℂ_[p])‖ < 1 := by rw [padicComplex_norm_prime₄]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
theorem padicComplex_norm_sub_le_max₄ (x y : ℂ_[p]) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by simpa [sub_eq_add_neg] using norm_add_le_max x (-y)
theorem norm_eq_of_norm_sub_lt_norm₂ (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have := norm_add_eq_max_of_norm_ne_norm h.ne
  rwa [sub_add_cancel, max_eq_right h.le] at this
theorem norm_eq_one_of_pow_eq_one_of_ne_zero₂ {n : ℕ} (o : n ≠ 0) (h : x ^ n = 1) : ‖x‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) o).1 (by rw [← norm_pow, h, norm_one])
theorem norm_le_of_hasSum_of_forall_le {f : ℕ → ℂ_[p]} (h : HasSum f S) (e : ∀ n, ‖f n‖ ≤ ε) : ‖S‖ ≤ ε :=
  le_of_tendsto' h.tendsto_sum_nat.norm fun _ => norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (e 0)) fun n _ => e n
theorem norm_sub_le_of_hasSum_tail {a : ℕ → ℂ_[p]} (h : HasSum (fun n => a n * c ^ n) S) (e : ∀ n, ‖a (n + 1) * c ^ (n + 1)‖ ≤ ε) : ‖S - a 0‖ ≤ ε := by
  simpa using norm_le_of_hasSum_of_forall_le ((hasSum_nat_add_iff' 1).2 h) e
theorem norm_coeff_le_maximum_principle {b : ℕ → ℂ_[p]} (h : ∀ ω : ℂ_[p], ‖ω‖ = 1 → ∃ S, HasSum (fun n => b n * ω ^ n) S ∧ ‖S‖ ≤ ε) (n : ℕ) : ‖b n‖ ≤ ε := by
  by_contra! l
  obtain ⟨S, u, e⟩ := h 1 norm_one
  have e0 := (norm_nonneg _).trans e
  have b0 := half_pos (e0.trans_lt l)
  obtain ⟨M, m⟩ := eventually_atTop.1 (u.summable.tendsto_atTop_zero.norm.eventually (ge_mem_nhds (by simpa using b0 : ‖(0 : ℂ_[p])‖ < ‖b n‖ / 2)))
  simp only [one_pow, mul_one] at m
  obtain ⟨N, d, o, t⟩ : ∃ N d : ℕ, n + (M + d + 1) = N ∧ ‖(N : ℂ_[p])‖ = 1 := ⟨p * (n + M) + 1, p * (n + M) - (n + M), by have := Nat.le_mul_of_pos_left (n + M) hp.out.pos; omega, by
    rw [← norm_one (α := ℂ_[p])]
    refine norm_eq_of_norm_sub_lt_norm₂ ?_
    push_cast
    rw [add_sub_cancel_right, norm_mul, norm_one, ← Nat.cast_add]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) padicComplex_norm_prime_lt_one₆ (norm_natCast_le_one _ _)⟩
  have : NeZero N := ⟨by omega⟩
  obtain ⟨ξ, q⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] N
  have x1 : ∀ i : ℕ, ‖ξ ^ i‖ = 1 := fun i => by rw [norm_pow, norm_eq_one_of_pow_eq_one_of_ne_zero₂ (NeZero.ne N) q.pow_eq_one, one_pow]
  choose R r1 r2 using fun i : ℕ => h (ξ ^ i) (x1 i)
  have s := norm_le_of_hasSum_of_forall_le (ε := ‖b n‖ / 2) ((hasSum_sum fun i (_ : i ∈ range N) => (r1 i).mul_right ((ξ ^ i) ^ (M + d + 1))).sub (hasSum_ite_eq n (b n * N))) fun j => by
    simp only [mul_assoc, ← pow_add, ← mul_sum, pow_right_comm ξ _ (j + _)]
    split_ifs with e
    · simp [e, o, q.pow_eq_one, b0.le]
    rw [sub_zero]
    obtain g | g := le_or_gt M j
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by rw [← pow_mul, x1])).trans (m j g)
    · have := mul_geom_sum (ξ ^ (j + (M + d + 1))) N
      rw [pow_right_comm, q.pow_eq_one, one_pow, sub_self, mul_eq_zero, sub_eq_zero, q.pow_eq_one_iff_dvd] at this
      rw [this.resolve_left fun w => e (by have := Nat.eq_of_dvd_of_lt_two_mul (by omega) w (by omega); omega)]
      simpa using b0.le
  have w := norm_eq_of_norm_sub_lt_norm₂ (s.trans_lt (by rw [norm_mul, t, mul_one]; exact half_lt_self (e0.trans_lt l)))
  rw [norm_mul, t, mul_one] at w
  exact l.not_ge (w ▸ norm_sum_le_of_forall_le_of_nonneg e0 fun i _ => by rw [norm_mul, ← pow_mul, x1, mul_one]; exact r2 i)
theorem norm_prime_pow_le_norm_factorial (n : ℕ) : ‖(p : ℂ_[p]) ^ n‖ ≤ ‖(n.factorial : ℂ_[p])‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) n.factorial, padicComplex_norm_algebraMap, Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 n.factorial_ne_zero), Padic.valuation_natCast, norm_pow,
    zpow_neg, zpow_natCast, ← inv_pow, ← padicComplex_norm_prime₄]
  exact pow_le_pow_of_le_one padicComplex_norm_prime_pos₂.le padicComplex_norm_prime_lt_one₆.le (padicValNat_factorial_le p n)
theorem norm_coeff_le_of_small_logDeriv {F L : ℕ → ℂ_[p]} (h : ∀ n, (n + 1 : ℕ) * F (n + 1) = ∑ q ∈ antidiagonal n, L q.1 * F q.2) (e : ε ≤ 1) (l : ∀ n, ‖L n * c ^ (n + 1)‖ ≤ ε) (n : ℕ) :
    ‖F (n + 1) * (p * c) ^ (n + 1)‖ ≤ ε * ‖F 0‖ := by
  have e0 := (norm_nonneg _).trans (l 0)
  refine le_trans (b := ‖(n + 1).factorial * F (n + 1) * c ^ (n + 1)‖) ?_ ?_
  · rw [mul_pow, mul_left_comm, mul_assoc, norm_mul, norm_mul (_ : ℂ_[p]) (_ * _)]; gcongr; exact norm_prime_pow_le_norm_factorial _
  induction n using Nat.strong_induction_on with
  | _ n i =>
    rw [Nat.factorial_succ, Nat.cast_mul, mul_right_comm _ _ (F _), h, sum_mul, sum_mul]
    refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun ⟨a, b⟩ m => ?_
    obtain rfl : a + b = n := mem_antidiagonal.1 m
    obtain ⟨d, u⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left b a)
    rw [u, show L a * F b * (b.factorial * d : ℕ) * c ^ (a + b + 1) = d * (L a * c ^ (a + 1) * (b.factorial * F b * c ^ b)) by push_cast; ring, norm_mul, norm_mul]
    refine (mul_le_of_le_one_left (by positivity) (norm_natCast_le_one _ _)).trans (mul_le_mul (l a) ?_ (norm_nonneg _) e0)
    cases b with
    | zero => simp
    | succ b => exact (i b (by omega)).trans (mul_le_of_le_one_left (norm_nonneg _) e)
theorem exists_rootOfUnity_norm_mul_norm_sub_le {ξ : ℂ_[p]} {n : ℕ} (q : IsPrimitiveRoot ξ (n + 1)) (t : ℂ_[p]) : ∃ η, η ^ (n + 1) = 1 ∧ ‖((n + 1 : ℕ) : ℂ_[p])‖ * ‖t - η‖ ≤ ‖t ^ (n + 1) - 1‖ := by
  obtain ⟨η, m, u⟩ := exists_min_image (Polynomial.nthRootsFinset (n + 1) (1 : ℂ_[p])) (fun η => ‖t - η‖) ⟨1, Polynomial.one_mem_nthRootsFinset n.succ_pos⟩
  simp only [Polynomial.mem_nthRootsFinset n.succ_pos] at m u
  refine ⟨η, m, ?_⟩
  have := congrArg (Polynomial.eval t) (X_pow_sub_C_eq_prod q n.succ_pos m)
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod, prod_range_succ', pow_zero, one_mul, Polynomial.eval_mul] at this
  rw [this, Nat.cast_succ, ← q.prod_one_sub_pow_eq_order, norm_mul, norm_prod, norm_prod]
  gcongr with i
  have := (padicComplex_norm_sub_le_max₄ (t - ξ ^ (i + 1) * η) (t - η)).trans (max_le le_rfl (u _ (by rw [mul_pow, pow_right_comm, q.pow_eq_one, m]; simp)))
  rwa [sub_sub_sub_cancel_left, ← one_sub_mul, norm_mul, norm_eq_one_of_pow_eq_one_of_ne_zero₂ n.succ_ne_zero m, mul_one] at this
variable (p) in
def padicComplexSubmonoid : Submonoid ℂ_[p] := ⟨⟨{x | ‖x - 1‖ < ‖(p : ℂ_[p])‖}, fun {a b} u v => by
  have := norm_add_le_max (a * (b - 1)) (a - 1)
  rw [norm_mul, norm_eq_of_norm_sub_lt_norm₂ (x := a) (y := 1) (by rw [norm_one]; exact u.trans padicComplex_norm_prime_lt_one₆), norm_one, one_mul, show a * (b - 1) + (a - 1) = a * b - 1 by ring] at this
  exact this.trans_lt (max_lt v u)⟩, by simpa using padicComplex_norm_prime_pos₂⟩
theorem eq_one_of_mem_padicComplexSubmonoid_of_pow (m : ℕ) : ∀ x ∈ padicComplexSubmonoid p, x ^ p ^ m = 1 → x = 1 := by
  induction m with
  | zero => simp
  | succ m i =>
    intro x u e
    have := mul_geom_sum x p
    rw [i _ (pow_mem u p) (by rwa [← pow_mul, ← pow_succ']), sub_self, mul_eq_zero, sub_eq_zero] at this
    refine this.resolve_right fun s => ?_
    obtain ⟨j, -, w⟩ := exists_norm_finsetSum_le_of_nonempty (nonempty_range_iff.2 hp.out.ne_zero) fun j => x ^ j - 1
    exact (show ‖x ^ j - 1‖ < _ from pow_mem u j).not_ge (by simpa [s] using w)
theorem pow_eq_pow_of_norm_sub_lt (γ : ℂ_[p] →+* ℂ_[p]) (iso : ∀ x, ‖γ x‖ = ‖x‖) {ξ α β α' β' : ℂ_[p]} {m n i j : ℕ} (o : p ^ m = n + 1) (q : IsPrimitiveRoot ξ (n + 1)) (g : γ ξ = ξ) (e : ξ ^ i * β = γ α) (e' : ξ ^ j * β' = γ α')
    (a : ‖α' ^ (n + 1) - α ^ (n + 1)‖ < ‖(p : ℂ_[p])‖ ^ (m + 1) * ‖α ^ (n + 1)‖) (b : ‖β' * α' ^ n - β * α ^ n‖ < ‖(p : ℂ_[p])‖ * ‖β * α ^ n‖) : ξ ^ j = ξ ^ i := by
  have a0 : α ≠ 0 := by rintro rfl; simp [(norm_nonneg _).not_gt, -norm_pow] at a
  have b0 : β ≠ 0 := by rintro rfl; simp [(norm_nonneg _).not_gt, -norm_mul] at b
  have x0 := q.ne_zero n.succ_ne_zero
  obtain ⟨η, u, v⟩ := exists_rootOfUnity_norm_mul_norm_sub_le q (α' / α)
  have h1 := norm_eq_one_of_pow_eq_one_of_ne_zero₂ n.succ_ne_zero u
  have h0 : η ≠ 0 := norm_ne_zero_iff.1 (h1 ▸ one_ne_zero)
  have t : α' / α / η ∈ padicComplexSubmonoid p := by
    rw [← div_lt_iff₀ (norm_pos_iff.2 (pow_ne_zero _ a0)), ← norm_div, ← div_sub_one (pow_ne_zero _ a0), ← div_pow, pow_succ ‖_‖, ← norm_pow, ← Nat.cast_pow, o] at a
    change ‖_‖ < _
    rw [div_sub_one h0, norm_div, h1, div_one]
    exact lt_of_mul_lt_mul_left (v.trans_lt a) (norm_nonneg _)
  have t' : γ (α' / α / η) ∈ padicComplexSubmonoid p := by
    change ‖_‖ < _
    rwa [← map_one γ, ← map_sub, iso]
  have s : γ η = η := by
    obtain ⟨k, -, rfl⟩ := q.eq_pow_of_pow_eq_one u
    rw [map_pow, g]
  rw [map_div₀, map_div₀, s, ← e, ← e'] at t'
  have r : β' * α' ^ n / (β * α ^ n) ∈ padicComplexSubmonoid p := by
    have := mul_ne_zero b0 (pow_ne_zero n a0)
    change ‖_‖ < _
    rwa [div_sub_one this, norm_div, div_lt_iff₀ (norm_pos_iff.2 this)]
  have w := (padicComplex_norm_sub_le_max₄ _ _).trans_lt (max_lt (mul_mem t' (pow_mem t n)) r)
  rw [sub_sub_sub_cancel_right, show ξ ^ j * β' / (ξ ^ i * β) / η * (α' / α / η) ^ n = ξ ^ j / ξ ^ i * (β' * α' ^ n / (β * α ^ n)) / η ^ (n + 1) by simp only [div_pow]; field_simp; ring,
    u, div_one, ← sub_one_mul, norm_mul, norm_eq_of_norm_sub_lt_norm₂ (x := _ / _) (y := 1) (by rw [norm_one]; exact r.trans padicComplex_norm_prime_lt_one₆), norm_one, mul_one] at w
  exact (div_eq_one_iff_eq (pow_ne_zero _ x0)).1 (eq_one_of_mem_padicComplexSubmonoid_of_pow m _ w (by rw [o, div_pow, pow_right_comm, pow_right_comm ξ i, q.pow_eq_one]; simp))
end ProPGrothendieck.CurveTowers.O
