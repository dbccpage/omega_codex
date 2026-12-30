import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part21
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Polynomial Finset ProPGrothendieck.CurveTowers.O ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IsUltrametricDist
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {ω u A ρ y : ℂ_[p]} {κ : ℝ}
theorem average_aeval_rootOfUnity_mul {P n : ℕ} (q : IsPrimitiveRoot ω P) (P0 : P ≠ 0) (f : ℤ[X]) (h : f.natDegree < n) :
    (P : ℂ_[p])⁻¹ * ∑ k ∈ range P, aeval (ω ^ k * u) f = ∑ i ∈ range n, if P ∣ i then f.coeff i * u ^ i else 0 := by
  simp only [aeval_eq_sum_range' h, zsmul_eq_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have e : ∑ k ∈ range P, (f.coeff i : ℂ_[p]) * (ω ^ k * u) ^ i = (∑ k ∈ range P, (ω ^ i) ^ k) * (f.coeff i * u ^ i) := by
    rw [sum_mul]; exact sum_congr rfl fun k _ => by ring
  rw [e]
  split_ifs with o
  · simp [(q.pow_eq_one_iff_dvd i).2 o, P0]
  · have := mul_geom_sum (ω ^ i) P
    rw [pow_right_comm, q.pow_eq_one, one_pow, sub_self] at this
    rw [(mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (mt (q.pow_eq_one_iff_dvd i).1 o)), zero_mul, mul_zero]
theorem norm_average_sub_one_pow_sub_le (p2 : p ≠ 2) {j i : ℕ} (q : IsPrimitiveRoot ω (p ^ j)) (u1 : ‖u‖ ≤ 1) (l : i < p ^ j) (n : ℕ) :
    ‖((p ^ j : ℕ) : ℂ_[p])⁻¹ * ∑ k ∈ range (p ^ j), (ω ^ k * u - 1) ^ (p ^ j * n + i) - (-1) ^ i * (u ^ p ^ j - 1) ^ n‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp.out (X : ℤ[X]) (-1) j
  rw [(hp.out.odd_of_ne_two p2).pow.neg_one_pow] at hr
  obtain ⟨f, hf⟩ := (Dvd.dvd.trans (⟨X * -1 * r, by rw [hr]; ring⟩ : (p : ℤ[X]) ∣ _) (sub_dvd_pow_sub_pow ((X + -1) ^ p ^ j) (X ^ p ^ j + -1) n)).mul_right ((X - C 1) ^ i)
  have e : ∀ k, (ω ^ k * u - 1) ^ (p ^ j * n + i) = (u ^ p ^ j - 1) ^ n * aeval (ω ^ k * u) ((X - C 1) ^ i : ℤ[X]) + p * aeval (ω ^ k * u) f := fun k => by
    have := congrArg (aeval (ω ^ k * u)) hf
    simp only [map_mul, map_sub, map_pow, map_add, map_neg, map_one, aeval_X, map_natCast, mul_pow, pow_right_comm ω k, q.pow_eq_one, one_pow, one_mul] at this ⊢
    rw [← this, pow_add, pow_mul, ← sub_eq_add_neg, ← sub_eq_add_neg]; ring
  simp only [e, sum_add_distrib, ← mul_sum]
  rw [mul_add, mul_left_comm, mul_left_comm _ (p : ℂ_[p]), average_aeval_rootOfUnity_mul q (NeZero.ne _) f (Nat.lt_succ_self _), average_aeval_rootOfUnity_mul q (NeZero.ne _) _ (n := p ^ j) (by rwa [natDegree_pow, natDegree_X_sub_C, mul_one]),
    sum_eq_single 0 (fun k m o => if_neg (Nat.not_dvd_of_pos_of_lt o.bot_lt (mem_range.1 m))) (by simp [NeZero.ne p])]
  simp only [dvd_zero, if_true, coeff_zero_eq_eval_zero, eval_pow, eval_sub, eval_X, eval_C, zero_sub, Int.cast_pow, Int.cast_neg, Int.cast_one, pow_zero, mul_one]
  rw [mul_comm, add_sub_cancel_left, mul_comm, ← padicComplex_norm_prime₄]
  exact norm_mul_le_right_of_norm_le_one (norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => by
    split_ifs
    exacts [(norm_mul_le_right_of_norm_le_one (norm_intCast_le_one _ _)).trans (norm_pow_le_one_of_norm_le_one₃ u1 k), by simp])
theorem invariant_series_eq_series_in_pow (p2 : p ≠ 2) {j : ℕ} (q : IsPrimitiveRoot ω (p ^ j)) (u1 : ‖u‖ ≤ 1) {c : ℕ → ℂ_[p]} (c1 : ∀ n, ‖c n‖ ≤ 1) (h : ∀ k, HasSum (fun n => c n * (ω ^ k * u - 1) ^ n) A) (M : ℕ) :
    ‖A - ∑ n ∈ range M, (∑ i ∈ range (p ^ j), (-1) ^ i * c (p ^ j * n + i)) * (u ^ p ^ j - 1) ^ n‖ ≤ max (p : ℝ)⁻¹ (‖u ^ p ^ j - 1‖ ^ M) := by
  have s := (hasSum_sum fun k (_ : k ∈ range (p ^ j)) => h k).mul_left ((p ^ j : ℕ) : ℂ_[p])⁻¹
  rw [sum_const, card_range, nsmul_eq_mul, inv_mul_cancel_left₀ (NeZero.ne _)] at s
  simp only [← mul_sum, mul_left_comm _ (c _)] at s
  have P0 := pow_pos hp.out.pos j
  have t := norm_sub_sum_range_le_of_hasSum s (p ^ j * M) (r := max (p : ℝ)⁻¹ (‖u ^ p ^ j - 1‖ ^ M)) fun n m => (norm_mul_le_right_of_norm_le_one (c1 n)).trans (by
    have a := norm_average_sub_one_pow_sub_le p2 q u1 (Nat.mod_lt n P0) (n / p ^ j)
    rw [Nat.div_add_mod] at a
    have b : ‖(-1) ^ (n % p ^ j) * (u ^ p ^ j - 1) ^ (n / p ^ j)‖ ≤ ‖u ^ p ^ j - 1‖ ^ M := by
      simpa using pow_le_pow_of_le_one (norm_nonneg _) (norm_sub_le_of_norm_le_of_norm_le (norm_pow_le_one_of_norm_le_one₃ u1 _) norm_one.le) ((Nat.le_div_iff_mul_le P0).2 (mul_comm M _ ▸ m))
    simpa only [sub_add_cancel] using ultrametric_norm_add_le₃ (a.trans (le_max_left _ _)) (b.trans (le_max_right _ _)))
  have e : ∀ f : ℕ → ℂ_[p], ∑ n ∈ range (p ^ j * M), f n = ∑ n ∈ range M, ∑ i ∈ range (p ^ j), f (p ^ j * n + i) := fun f => by
    clear t
    induction M with
    | zero => simp
    | succ M i => rw [mul_add_one, sum_range_add, i, sum_range_succ]
  rw [e] at t
  convert ultrametric_norm_add_le₃ t (norm_sum_le_of_forall_le_of_nonneg (s := range M) (by positivity) fun n _ => norm_sum_le_of_forall_le_of_nonneg (s := range (p ^ j)) (by positivity) fun i m =>
    ((norm_mul_le_right_of_norm_le_one (c1 (p ^ j * n + i))).trans (norm_average_sub_one_pow_sub_le p2 q u1 (mem_range.1 m) n)).trans (le_max_left _ _)) using 2
  simp only [mul_sub, sum_sub_distrib, sum_mul, mul_left_comm (c _) ((-1) ^ _), mul_assoc]
  ring
theorem c5_le1 {E : Type} [NormedField E] [IsUltrametricDist E] {a b : E} {n : ℕ} (n0 : n ≠ 0) (h : ‖a ^ n - b‖ ≤ 1) (o : ‖b‖ ≤ 1) : ‖a‖ ≤ 1 := by
  have := (norm_add_le_max _ _).trans (max_le h o)
  rwa [sub_add_cancel, norm_pow, pow_le_one_iff_of_nonneg (norm_nonneg _) n0] at this
theorem c5_pol {t g : ℕ → Qb p} {N : ℕ} (k : (p : ℝ)⁻¹ ≤ κ) (t1 : ∀ n, ‖t n‖ ≤ 1) (h : ∀ n, ‖t n ^ p ^ N - g n‖ ≤ κ) {ρ : Qb p} (r1 : ‖ρ‖ ≤ 1) (y1 : ‖y‖ ≤ 1) (r : ‖(ρ : ℂ_[p]) ^ p ^ N - y‖ ≤ κ) (M : ℕ) :
    ‖(((PowerSeries.trunc M (.mk t)).eval ρ : Qb p) : ℂ_[p])‖ ≤ 1 ∧ ‖(((PowerSeries.trunc M (.mk t)).eval ρ : Qb p) : ℂ_[p]) ^ p ^ N - ∑ n ∈ range M, g n * y ^ n‖ ≤ κ := by
  have e : (((PowerSeries.trunc M (.mk t)).eval ρ : Qb p) : ℂ_[p]) = ∑ n ∈ range M, (t n : ℂ_[p]) * ρ ^ n := by
    simp [← eval₂_id, PowerSeries.eval₂_trunc_eq_sum_range, PadicComplex.coe_eq]
  simp only [← PadicComplex.norm_extends, PadicComplex.coe_eq, map_sub, map_pow] at *
  have b := fun n => (norm_mul_le_right_of_norm_le_one (t1 n)).trans (norm_pow_le_one_of_norm_le_one₃ r1 n)
  rw [e]
  refine ⟨norm_sum_le_of_forall_le_of_nonneg zero_le_one fun n _ => b n, ?_⟩
  convert ultrametric_norm_add_le₃ ((norm_sum_pow_sub_sum_pow_le b N M).trans (by simpa using k)) (norm_sum_le_of_forall_le_of_nonneg (s := range M) ((norm_nonneg _).trans r) fun n _ =>
    ultrametric_norm_add_le₃ ((norm_mul_le_right_of_norm_le_one (norm_pow_le_one_of_norm_le_one₃ (t1 n) (p ^ N))).trans ((norm_pow_sub_pow_le_norm_sub₇ (norm_pow_le_one_of_norm_le_one₃ r1 _) y1 n).trans r)) ((norm_mul_le_right_of_norm_le_one (norm_pow_le_one_of_norm_le_one₃ y1 n)).trans (h n))) using 2
  rw [sub_add, ← sum_sub_distrib]
  exact congrArg _ (sum_congr rfl fun n _ => by ring)
theorem exists_teichmuller_norm_sub_lt_one {a : Qb p} (h : ‖a‖ ≤ 1) : ∃ t, PadicElementCondition t ∧ ‖a - t‖ < 1 := by
  rcases h.eq_or_lt with h | h
  · obtain ⟨N, ω, a, b, c⟩ := AbsoluteGenusZero.exists_teichmuller_rootOfUnity_near h
    exact ⟨ω, padicElementCondition_of_pow_eq_one a b, c⟩
  · exact ⟨0, ⟨1, one_ne_zero, by simp [hp.out.ne_zero]⟩, by simpa⟩
theorem exists_uniform_teichmuller_pow_approx (K : IntermediateField ℚ_[p] (Qb p)) [FiniteDimensional ℚ_[p] K] : ∃ κ < (1 : ℝ), ∀ a ∈ K, ‖a‖ ≤ 1 → ∀ b, ∃ t, PadicElementCondition t ∧ ‖t ^ p ^ b - a‖ ≤ κ := by
  have : FiniteDimensional ℚ_[p] K.toSubmodule := ‹_›
  have := FiniteDimensional.proper ℚ_[p] K.toSubmodule
  obtain ⟨κ, h⟩ := (isCompact_closedBall (0 : K.toSubmodule) 1).elim_directed_cover (fun κ : Set.Iio (1 : ℝ) => ⋃ t ∈ {t | PadicElementCondition t}, {a | ‖a.1 - t‖ < κ})
    (fun κ => isOpen_biUnion fun t _ => isOpen_lt (by fun_prop) continuous_const) (fun a m => by
      obtain ⟨t, i, j⟩ := exists_teichmuller_norm_sub_lt_one (a := a.1) (by simpa using m)
      obtain ⟨κ, k, l⟩ := exists_between j
      exact Set.mem_iUnion.2 ⟨⟨κ, l⟩, Set.mem_biUnion i k⟩) (Monotone.directed_le fun a b l => Set.iUnion₂_mono fun t _ c o => lt_of_lt_of_le (α := ℝ) o l)
  refine ⟨κ, κ.2, fun a m o b => ?_⟩
  obtain ⟨t, ⟨n, n0, i⟩, j⟩ := Set.mem_iUnion₂.1 (h (a := ⟨a, m⟩) (by simpa using o))
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 n0.bot_lt
  refine ⟨t ^ p ^ (n * b), ⟨_, n0, by rw [pow_right_comm, i]⟩, le_trans (le_of_eq ?_) j.le⟩
  rw [← pow_mul, ← pow_add, ← add_one_mul, pow_mul, norm_sub_rev]
  congr 2
  induction b with
  | zero => simp
  | succ b k => rw [pow_succ, pow_mul, k, i]
theorem exists_teichmuller_valuation_sub_ge {K : IntermediateField ℚ_[p] (Qb p)} {E : ℕ} {ϖ a : Qb p} (ba : Ba K E ϖ) (m : a ∈ K) (h : ‖a‖ ≤ 1) : ∃ t, PadicElementCondition t ∧ ValuationAtLeast₂ (a - t) (1 / E) := by
  obtain ⟨t, i, j⟩ := exists_teichmuller_norm_sub_lt_one h
  refine ⟨t, i, (eq_or_ne (a - t) 0).elim (fun e => by rw [e, ValuationAtLeast₂, norm_zero]; positivity) fun e => ?_⟩
  obtain ⟨n, o⟩ := ba.2.2.2.2.2 _ (sub_mem m (ba.2.2.1 t i)) e
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have E0 : (0 : ℝ) < E := by exact_mod_cast ba.2.1.bot_lt
  rw [o, ← Real.rpow_zero p, Real.rpow_lt_rpow_left_iff p1, neg_lt_zero, div_pos_iff_of_pos_right E0, Int.cast_pos] at j
  exact o.trans_le (Real.rpow_le_rpow_of_exponent_le p1.le (neg_le_neg (div_le_div_of_nonneg_right (by exact_mod_cast j) E0.le)))
omit hp in
theorem pow_prime_pow_add_of_compatible_roots {M : Type} [Monoid M] {ζ : ℕ → M} (h : ∀ m, ζ (m + 1) ^ p = ζ m) (m j : ℕ) : ζ (m + j) ^ p ^ j = ζ m := by
  induction j with
  | zero => simp
  | succ j i => rw [pow_succ', pow_mul, ← add_assoc, h, i]
theorem norm_sub_le_rpow_of_norm_pow_sub_pow_le {a b : ℂ_[p]} {N : ℕ} {r : ℝ} (a1 : ‖a‖ ≤ 1) (b1 : ‖b‖ ≤ 1) (r1 : r ≤ 1) (h : ‖a ^ p ^ N - b ^ p ^ N‖ ≤ (p : ℝ) ^ (-r)) : ‖a - b‖ ≤ (p : ℝ) ^ (-(r / p ^ N)) := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have := norm_sub_le_of_norm_le_of_norm_le h ((norm_pow_sub_sub_pow_sub_pow_le a1 b1 N).trans (by simpa [← Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le p1.le (neg_le_neg r1)))
  rw [sub_right_comm _ ((a - b) ^ _), sub_sub_cancel, norm_pow] at this
  refine le_of_pow_le_pow_left₀ (NeZero.ne (p ^ N)) (by positivity) (this.trans_eq ?_)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_pow, neg_mul, div_mul_cancel₀ _ (by positivity)]
theorem inv_prime_lt_one₄ : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
theorem c5_y (k : κ < 1) (j : ℕ) : ∃ c : ℂ_[p], ‖c - 1‖ < 1 ∧ κ < ‖c ^ p ^ j - 1‖ := by
  obtain ⟨n, h⟩ := exists_pow_lt_of_lt_one (padicComplex_norm_prime_pos₂ (p := p)) k
  have n0 : n ≠ 0 := by rintro rfl; exact h.not_gt (by simpa using padicComplex_norm_prime_lt_one₆)
  obtain ⟨y, e⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) n0.bot_lt
  obtain ⟨c, f⟩ := IsAlgClosed.exists_pow_nat_eq (y + 1) (pow_pos hp.out.pos j)
  have y1 : ‖y‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) n0).1 (by rw [← norm_pow, e]; exact padicComplex_norm_prime_lt_one₆)
  refine ⟨c, (pow_lt_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne (p ^ j))).1 ?_, lt_of_pow_lt_pow_left₀ n (norm_nonneg _) (by rwa [f, add_sub_cancel_right, ← norm_pow, e])⟩
  have := ultrametric_norm_sub_lt₄ y1 ((norm_pow_sub_sub_pow_sub_pow_le (c5_le1 (a := c) (NeZero.ne (p ^ j)) (by simpa [f] using y1.le) norm_one.le) norm_one.le j).trans_lt (by simpa using inv_prime_lt_one₄))
  rwa [f, one_pow, show ∀ a, y - (y + 1 - a - 1) = a by intro; ring, norm_pow] at this
theorem norm_sub_add_mul_le_rpow_neg_min (p2 : p ≠ 2) {h s d ψ S Ψ β ϖ : ℂ_[p]} {δ ν : ℝ} {j i k : ℕ} (j0 : j ≠ 0) (hν : ν = p ^ (i + 1) / (p - 1)) (e1 : ‖h - s - d‖ ≤ (p : ℝ) ^ (-δ)) (e2 : ‖S - s‖ ≤ (p : ℝ) ^ (-δ))
    (e3 : ‖d - ϖ * ψ‖ ≤ ‖ϖ‖ ^ 2) (e4 : ‖ψ - Ψ‖ ≤ (p : ℝ) ^ (-(1 / (p - 1) / p ^ (i + k) : ℝ))) (e5 : ‖β - ϖ‖ ≤ (p : ℝ) ^ (-(1 / p ^ k : ℝ))) (e6 : ‖Ψ‖ ≤ 1) (e7 : ‖ϖ‖ = (p : ℝ) ^ (-(ν / p ^ (j + (i + k))))) :
    ‖h - (S + β * Ψ)‖ ≤ (p : ℝ) ^ (-min δ ((ν + min ν ((p ^ j - p) / (p - 1))) / p ^ (j + (i + k)))) := by
  have p3 : (3 : ℝ) ≤ p := by exact_mod_cast lt_of_le_of_ne hp.out.two_le p2.symm
  have p0 : (0 : ℝ) < p - 1 := by linarith
  have mo : ∀ {a b : ℝ}, a ≤ b → (p : ℝ) ^ (-b) ≤ (p : ℝ) ^ (-a) := fun l => Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg l)
  have l2 : (ν + min ν ((p ^ j - p) / (p - 1))) / p ^ (j + (i + k)) ≤ ν / p ^ (j + (i + k)) + ν / p ^ (j + (i + k)) := by rw [← add_div]; gcongr; exact min_le_left _ _
  rw [show h - (S + β * Ψ) = h - s - d - (S - s) + (d - ϖ * ψ + (ϖ * (ψ - Ψ) - Ψ * (β - ϖ))) by ring]
  refine ultrametric_norm_add_le₃ ((norm_sub_le_of_norm_le_of_norm_le e1 e2).trans (mo (min_le_left _ _))) ((ultrametric_norm_add_le₃ (e3.trans ?_) (norm_sub_le_of_norm_le_of_norm_le ?_ ((norm_mul_le_right_of_norm_le_one e6).trans (e5.trans (mo (l2.trans ?_)))))).trans (mo (min_le_right _ _)))
  · rw [e7, sq, ← Real.rpow_add (by linarith), ← neg_add]
    exact mo l2
  · rw [norm_mul, e7]
    refine (mul_le_mul_of_nonneg_left e4 (by positivity)).trans ?_
    rw [← Real.rpow_add (by linarith), ← neg_add, add_div]
    refine mo (add_le_add_right (le_trans (b := (p ^ j / (p - 1) / p ^ (j + (i + k)) : ℝ)) ?_ (le_of_eq (by rw [pow_add]; field_simp))) _)
    gcongr
    exact (min_le_right _ _).trans (by gcongr; linarith)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.2 j0.bot_lt
    have := one_le_pow₀ (show (1 : ℝ) ≤ p by linarith) (n := j)
    rw [hν]
    simp only [pow_add, pow_one]
    field_simp
    nlinarith
end ProPGrothendieck.CurveTowers.C
