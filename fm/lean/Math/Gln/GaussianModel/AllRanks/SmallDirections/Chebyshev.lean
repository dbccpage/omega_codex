import Gln.GaussianModel.AllRanks.SmallDirections.PoissonSums
import Gln.GaussianModel.AllRanks.SmallDirections.FejerBounds
import Gln.GaussianModel.Foundations.Zeros.RiemannZeta.Mertens

noncomputable section

namespace Grand

open NumberField Real Finset Filter Topology Weil Scalar Test
open scoped FourierTransform

variable {n N : ℕ} {C X R c : ℝ} {K : Type} [Field K] [NumberField K] {b : K} {F : (Fin n → 𝔸) → ℝ}

namespace Scalar

theorem add_log_le (c : 1 ≤ C) (r : 1 ≤ R) : C + log R ≤ C * R := by nlinarith [log_le_sub_one_of_pos (one_pos.trans_le r)]

theorem deg_logs_nat (N : ℕ) : deg |logs (N : K)| ≤ 2 * log N := by
  simpa using deg_abs_le (sub_nonneg.1 (zeros_nonneg (K := K) N)) (smul_nonneg (log_natCast_nonneg N) infty_nonneg)

theorem posLog_nat_mul_le (N : ℕ) (b : K) : log⁺ (house (N * b)) ≤ log N + log⁺ (house b) := by rw [house_nat_mul]; exact posLog_nat_mul

theorem abs_logs_add_le (z : N ≠ 0) (x : K) (D) : |logs x + D| ≤ |logs (N * x) + D| + |logs (N : K)| := by
  obtain rfl | h := eq_or_ne x 0
  · simp
  · rw [logs_mul (mod_cast z) h, ← abs_neg (logs (N : K))]; exact le_of_eq_of_le (congrArg _ (by abel)) (abs_add_le ..)

open Classical in
theorem exists_integers (z : N ≠ 0) (x : 0 < X) (L : Finset (Fin n → ℚ)) (η) (R : ℝ) :
    ∃ L' : Finset (Fin n → ℤ), #{l ∈ L | dualPt X η l ∈ box n R N} ≤ #L' ∧ ∀ l ∈ L', ∀ i, |l i - N * η i| ≤ R * N / X := by
  refine ⟨Finset.preimage {l ∈ L | dualPt X η l ∈ box n R N} _ (frac_injective z).injOn, card_le_card_of_surjOn (frac N) fun l m => ?_, fun l m i => ?_⟩
  · obtain ⟨u, rfl⟩ := (ratToFinite_mem_iff (t := l)).1 (mem_filter.1 m).2.2
    exact ⟨u, mem_preimage.2 m, rfl⟩
  grw [mul_div_assoc, ← abs_le_of_mem_box (mem_filter.1 (mem_preimage.1 m)).2 i, ← abs_of_pos (a := N / X) (by positivity), ← abs_mul]
  exact le_of_eq (congrArg _ (by simp [dualPt, frac_apply]; field))

theorem Spread.summable (h : Spread F c) (f : ∀ x, 0 ≤ F x) (x : 1 ≤ X) (η) : Summable fun l => F (dualPt X η l) :=
  summable_of_sum_le (c := 5 ^ n * c) (fun _ => f _) fun L => by
    simpa using h.le (a := 5 ^ n) L (m := 1) (dualPt X η) (by simp) (by simp) fun R r N z => by
      obtain ⟨L', a, b⟩ := exists_integers z (one_pos.trans_le x) L η R
      have : (1 : ℝ) ≤ N := mod_cast z.bot_lt
      simp only [Pi.one_apply, sum_const, nsmul_one]
      grw [a, card_near_le (by positivity) b, ← mul_pow, div_le_self (by positivity) x]; gcongr 1; nlinarith

end Scalar

namespace SmallDir

variable (S : SmallDir n C X K)

theorem nat_mul_mem (h : b ∈ S.members) (N : ℕ) : N * b ∈ S.members := by simpa using nsmul_mem h N

theorem mul_site (z : N ≠ 0) (b u) : N * (b + S.site (frac N u)) = N * b + S.int u := by
  rw [frac, map_smul]; simp [int_eq, mul_add, Algebra.smul_def, z]

def duals (M : ℕ) (F : (Fin n → 𝔸) → ℝ) : Divisor K := S.dual fun a => ∑' l, F (dualPt X (fun i => M * S.characterFrequency a i) l)

theorem deg_duals_le {M : ℕ} (z : M ≠ 0) (h : Spread F c) (f : ∀ x, 0 ≤ F x) : deg (S.duals M F) ≤ 40 * (16 * (n + 1)) ^ n * (C * M) * c := by
  obtain ⟨s, m, p, e⟩ := S.exists_masses
  have x := S.pos
  have o := S.one_le_const
  rw [duals, e]
  refine le_of_tendsto' (x := atTop) (tendsto_finsetSum s fun a _ => Tendsto.const_mul (m a) (h.summable f S.one_le _).hasSum) fun L => ?_
  simp only [mul_sum]; rw [← sum_product']
  refine h.le _ _ (fun _ => p _) (by positivity) fun R r N w => ?_
  choose L' a b using fun a => exists_integers w x L (fun i => M * S.characterFrequency a i) R
  have := S.deg_dual_card_le (R := M) (ρ := R * N / X) (mul_ne_zero w z)
    (by rw [div_mul_cancel₀ _ x.ne']; exact one_le_mul_of_one_le_of_one_le r (mod_cast w.bot_lt)) (by push_cast; field_simp; exact r) L' (by simpa [mul_assoc] using b)
  grw [e, div_mul_cancel₀ _ x.ne', log_of_nat_eq_posLog, add_log_le o (mod_cast z.bot_lt), mul_pow] at this
  refine le_trans ?_ (this.trans_eq (by ring))
  rw [sum_filter, sum_product]
  exact sum_le_sum fun i _ => by have := p i; grw [← a i]; simp [← sum_filter, mul_comm]

theorem sum_err_le (h : b ∈ S.members) (z : N ≠ 0) (r : 1 ≤ R) :
    ∑ u ∈ cube n (R * N * X), deg |logs (b + S.site (frac N u)) + S.bias (N * (b + S.site (frac N u)))| ≤
      80 * (C + log⁺ (house b) + log N + log R) * (100 * (R * N) * X) ^ n := by
  have o := one_le_mul_of_one_le_of_one_le r (Nat.one_le_cast.2 z.bot_lt)
  have x := S.one_le
  have := log_natCast_nonneg N
  grw [sum_le_sum fun u _ => deg_mono (abs_logs_add_le z _ _)]
  simp only [map_add, sum_add_distrib, S.mul_site z, ← FewResiduesSubgroup.rest.eq_1]
  grw [S.sum_rest_le (S.nat_mul_mem h N) o, deg_logs_nat, sum_const, nsmul_eq_mul, card_cube_le' (one_le_mul_of_one_le_of_one_le o x), posLog_nat_mul_le,
    log_mul (by positivity) (by positivity), show 3 * (R * N * X) ≤ 100 * (R * N) * X by nlinarith, mul_comm _ (2 * _), ← add_mul]
  gcongr ?_ * _; linarith [S.one_le_const, posLog_nonneg (x := house b), log_nonneg r]

theorem exists_cube (h : b ∈ S.members) (r : 1 ≤ R) (z : N ≠ 0) : ∃ D ≥ 0, deg D ≤ (80 * 100 ^ n + 3) * (C + log⁺ (house b)) * (R * N) ^ (n + 1) * X ^ n ∧
    ∀ u ∈ cube n (R * N * X), |logs (b + S.site (frac N u))| ≤ D := by
  let err (u) := |logs (b + S.site (frac N u)) + S.bias (N * (b + S.site (frac N u)))|
  have x := S.pos
  have o : (1 : ℝ) ≤ N := mod_cast z.bot_lt
  have c : 1 ≤ C + log⁺ (house b) := le_add_of_le_of_nonneg S.one_le_const posLog_nonneg
  refine ⟨∑ u ∈ cube n (R * N * X), err u + S.depth, add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) S.depth_nonneg, ?_, fun u m => ?_⟩
  · have : 3 * X ^ n ≤ 3 * (C + log⁺ (house b)) * (R * N) ^ (n + 1) * X ^ n := by grw [← c, ← o, ← r]; simp
    grw [map_add, map_sum, S.sum_err_le h z r, add_log_le c o, add_log_le (by nlinarith) r, S.deg_depth (by positivity), this]; exact le_of_eq (by ring)
  grw [← single_le_sum (f := err) (fun _ _ => abs_nonneg _) m, ← S.abs_bias_le (N * (b + S.site (frac N u))), ← abs_neg (S.bias _)]
  exact le_of_eq_of_le (by rw [add_neg_cancel_right]) (abs_add_le ..)

variable (n)

theorem deg_logs_le : ∃ A > 0, ∀ {K : Type} [Field K] [NumberField K] {C X} (S : SmallDir n C X K), ∀ x ∈ S.members,
    deg |logs x| ≤ 2 * (C + log⁺ (house x) + n * log X + A) := by
  obtain ⟨A, h⟩ := GaussianFoundations.Zeros.mertens_primes
  refine ⟨|A| + 1, by positivity, fun {K _ _ C X} S x m => ?_⟩
  have a : 0 ≤ S.cap + log⁺ (house x) • infty K + (primes K (X ^ n)).times fun v => (char v : ℝ)⁻¹ :=
    add_nonneg (add_nonneg S.cap_nonneg (smul_nonneg posLog_nonneg infty_nonneg)) fun v => mul_nonneg (primes_nonneg _ v) (by simp)
  refine (deg_abs_le ?_ a).trans ?_
  · obtain rfl | z := eq_or_ne x 0
    · simpa using a
    rw [← add_sub_cancel_right (logs x) (S.bias x), sub_eq_add_neg]
    exact add_le_add (S.rest_le m z) fun v => (mul_neg ..).ge.trans (mul_le_mul_of_nonneg (S.depth_le v) (neg_hit_le_inv _) (S.depth_nonneg v) (by simp))
  have := (abs_le.1 (h (X ^ n) (one_le_pow₀ S.one_le))).2
  simp only [map_add, map_smul, deg_primes_times _ fun p => (p : ℝ)⁻¹, inv_mul_eq_div, deg_infty, deg_logs, smul_eq_mul, log_pow] at this ⊢
  linarith [S.deg_cap, le_abs_self A]

theorem exists_window : ∃ A > 0, ∀ {K : Type} [Field K] [NumberField K] {C X} (S : SmallDir n C X K), ∀ b ∈ S.members, ∀ T T', ∀ N : ℕ, N ≠ 0 →
    ∃ D ≥ 0, deg D ≤ A * (C + log⁺ (house b)) * N ^ (n + 1) * X ^ (-(1 / 8) : ℝ) * X ^ n ∧
      ∀ φ : Test (Fin n) ℝ, Lives N φ → Covers X T φ → Covers X T' φ → |S.scalar b T φ - S.scalar b T' φ| ≤ decay φ • D := by
  obtain ⟨A, p, slow⟩ := sum_slow_le n
  obtain ⟨B, q, triv⟩ := deg_logs_le n
  refine ⟨A * (2 * (B + 8 * (n + 1))), by positivity, fun {K _ _ C X} S b m T T' N z => ?_⟩
  let w (t : Fin n → ℚ) : ℝ := if ‖t‖ ≤ X ^ 2 then 0 else 1
  have x := S.pos
  have c := S.one_le_const
  have lb := posLog_nonneg (x := house b)
  have o : (1 : ℝ) ≤ N := mod_cast z.bot_lt
  refine ⟨∑ t ∈ T ∪ T', (w t * major N (addr X t)) • |logs (b + S.site t)|, sum_nonneg fun t _ =>
    smul_nonneg (mul_nonneg (by positivity) (major_nonneg ..)) (abs_nonneg _), ?_, fun φ l a a' => ?_⟩
  · simp only [map_sum, map_smul, smul_eq_mul, mul_right_comm (w _)]
    refine (slow _ N X (2 * (B + 8 * (n + 1)) * ((C + log⁺ (house b)) * N) * X ^ (-(1 / 8) : ℝ)) z S.one_le
      (fun t => mul_nonneg (by positivity) (deg_abs_nonneg _)) (fun R r u l => ?_) _).trans_eq (by ring)
    dsimp only [w]; split_ifs with k
    · rw [zero_mul]; positivity
    have far : X ≤ R := by nlinarith
    have a := deg_mono (abs_logs_add_le z (b + S.site (frac N u)) 0)
    grw [add_zero, add_zero, map_add, deg_logs_nat, S.mul_site z, triv S _ (add_mem (S.nat_mul_mem m N) (S.int_mem_members u)),
      S.posLog_add_le (R := N * R) _ (by rwa [norm_frac, div_le_iff₀' (by positivity), ← mul_assoc] at l), posLog_nat_mul_le, posLog_nat_mul,
      posLog_of_one_le r, log_le_log x far] at a
    calc _ ≤ 2 * (B + 8 * (n + 1)) * (C + log⁺ (house b) + log N + log (R ^ (1 / 8 : ℝ))) := by
          rw [log_rpow (by positivity)]; nlinarith [log_nonneg r, log_nonneg o, n.cast_nonneg (α := ℝ)]
      _ ≤ 2 * (B + 8 * (n + 1)) * ((C + log⁺ (house b)) * N) * R ^ (-(1 / 8) + 1 / 4 : ℝ) := by
          grw [add_log_le (by linarith) o, add_log_le (by nlinarith) (one_le_rpow r (by simp))]; norm_num [mul_assoc]
      _ ≤ _ := by grw [rpow_add (by positivity), rpow_le_rpow_of_nonpos x far (show -(1 / 8) ≤ (0 : ℝ) by simp), ← mul_assoc]
  have e (U) (h : U ⊆ T ∪ T') : S.scalar b U φ = ∑ t ∈ T ∪ T', (if t ∈ U then φ (addr X t) else 0) • logs (b + S.site t) := by
    simp only [ite_smul, zero_smul, sum_ite_mem, inter_eq_right.2 h, scalar]
  rw [e T subset_union_left, e T' subset_union_right, ← sum_sub_distrib, smul_sum]
  simp only [← sub_smul, smul_smul]
  refine (Weil.abs_sum_le _ _ _).trans (sum_le_sum fun t _ => smul_le_smul_of_nonneg_right ?_ (abs_nonneg _))
  by_cases k : ‖t‖ ≤ X ^ 2
  · by_cases e : φ (addr X t) = 0 <;> simp [w, k, e, a t k, a' t k]
  · simp only [w, k, ↓reduceIte, one_mul]; exact le_trans (by split_ifs <;> simp) (l.norm_le _)

theorem deg_window_le : ∃ A > 0, ∀ {K : Type} [Field K] [NumberField K] {C X} (S : SmallDir n C X K), ∀ b ∈ S.members, ∀ T T', ∀ N : ℕ, N ≠ 0 →
    ∀ φ : Test (Fin n) ℝ, Lives N φ → Covers X T φ → Covers X T' φ →
      deg |S.scalar b T φ - S.scalar b T' φ| / X ^ n ≤ A * (C + log⁺ (house b)) * N ^ (n + 1) * decay φ * X ^ (-(1 / 8) : ℝ) := by
  obtain ⟨A, p, h⟩ := exists_window n
  refine ⟨A, p, fun S b m T T' N z φ l a a' => ?_⟩
  obtain ⟨D, -, d, k⟩ := h S b m T T' N z
  grw [div_le_iff₀ (pow_pos S.pos n), deg_mono (k φ l a a'), map_smul, smul_eq_mul, d]; exact le_of_eq (by ring)

theorem exists_local : ∃ A > 0, ∀ {K : Type} [Field K] [NumberField K] {C X} (S : SmallDir n C X K), ∀ b ∈ S.members, ∀ T, ∀ N : ℕ, N ≠ 0 →
    ∃ D ≥ 0, deg D ≤ A * (C + log⁺ (house b)) * N ^ (n + 1) * X ^ n ∧
      ∀ φ : Test (Fin n) ℝ, Lives N φ → Covers X T φ → |S.scalar b T φ| ≤ decay φ • D + X ^ n • S.duals N (‖hat φ ·‖) := by
  obtain ⟨A, p, window⟩ := exists_window n
  obtain ⟨B, q, sums⟩ := sum_addr_le n
  refine ⟨A + B * 320 * 100 ^ n + 3, by positivity, fun {K _ _ C X} S b m T N z => ?_⟩
  have x := S.pos
  have o : (1 : ℝ) ≤ N := mod_cast z.bot_lt
  have c : 1 ≤ C + log⁺ (house b) := le_add_of_le_of_nonneg S.one_le_const posLog_nonneg
  obtain ⟨U₀, tail⟩ := (summable_major (n := n) z S.one_le).vanishing (Iic_mem_nhds one_pos)
  set U := U₀ ∪ (cube n (X ^ 2 * N)).image (frac N)
  obtain ⟨D, d, le, change⟩ := window S b m T U N z
  let err (t) := logs (b + S.site t) + S.bias (N * (b + S.site t))
  refine ⟨D + ∑ t ∈ U, major N (addr X t) • |err t| + S.depth,
    add_nonneg (add_nonneg d (sum_nonneg fun _ _ => smul_nonneg (major_nonneg ..) (abs_nonneg _))) S.depth_nonneg, ?_, fun φ l cov => ?_⟩
  · have a := sums (deg |err ·|) N X (320 * ((C + log⁺ (house b)) * N) * (100 * N * X) ^ n) z x (fun _ => deg_abs_nonneg _) (fun R r => by
      grw [S.sum_err_le m z r, add_log_le c o]
      have := add_log_le (one_le_mul_of_one_le_of_one_le c o) (one_le_rpow r (z := 1 / 4) (by simp))
      rw [log_rpow (by positivity)] at this
      grw [show (C + log⁺ (house b)) * N + log R ≤ 4 * ((C + log⁺ (house b)) * N * R ^ (1 / 4 : ℝ)) by nlinarith]; exact le_of_eq (by ring)) U
    have : 3 * X ^ n ≤ 3 * (C + log⁺ (house b)) * N ^ (n + 1) * X ^ n := by grw [← c, ← o]; simp
    simp only [map_add, map_sum, map_smul, smul_eq_mul, mul_comm (major ..)]
    grw [rpow_le_one_of_one_le_of_nonpos S.one_le (by simp)] at le
    linear_combination le + a + S.deg_depth (by positivity) + this
  have a := change φ l cov fun t s e => by
    obtain ⟨u, rfl⟩ := ratToFinite_mem_iff.1 (l _ e)
    exact mem_union_right _ (mem_image_of_mem _ ((mem_cube (by positivity)).2 (by rwa [norm_frac, div_le_iff₀ (by positivity)] at s)))
  have e : |∑ t ∈ U, φ (addr X t) • err t| ≤ decay φ • ∑ t ∈ U, major N (addr X t) • |err t| := by
    simp only [smul_sum, smul_smul]; exact (Weil.abs_sum_le _ _ _).trans (sum_le_sum fun t _ => smul_le_smul_of_nonneg_right (l.norm_le _) (abs_nonneg _))
  have f : |∑ t ∈ U, φ (addr X t) • S.bias (N * (b + S.site t))| ≤ X ^ n • S.duals N (‖hat φ ·‖) + decay φ • S.bias 0 := by
    rw [S.sum_bias, S.bias_eq, duals, ← map_smul, ← map_smul, ← map_add]
    refine S.abs_dual_le fun a => (Complex.abs_re_le_norm _).trans ?_
    obtain ⟨s, h⟩ := hasSum_poisson (toComplex φ) x fun i => N * S.characterFrequency a i
    have w (t) : φ (addr X t) * S.modeCharacter a (N * (b + S.site t)) = S.modeCharacter a (N * b) * (toComplex φ (addr X t) * 𝐞 (∑ i, N * S.characterFrequency a i * t i)) := by
      by_cases e : φ (addr X t) = 0
      · simp [e]
      obtain ⟨u, rfl⟩ := ratToFinite_mem_iff.1 (l _ e)
      rw [S.mul_site z, S.modeCharacter_add a (S.nat_mul_mem m N) (S.int_mem_members u), exponential_int, mul_left_comm]; congr 5; ext; simp [frac_apply]; field
    simp only [w, ← mul_sum, norm_mul, FewResiduesSubgroup.norm_modeCharacter, one_mul]
    refine (norm_le_norm_add_norm_sub (X ^ n * ∑' l, hat φ (dualPt X (fun i => N * S.characterFrequency a i) l)) _).trans (add_le_add ?_ ?_)
    · simpa [abs_of_pos x, x] using! norm_tsum_le_tsum_norm s
    refine le_of_tendsto (x := atTop) (Tendsto.sub_const h _).norm ((eventually_ge_atTop U).mono fun V u => ?_)
    grw [← sum_sdiff_eq_sub u, norm_sum_le_of_le _ (n := fun t => decay φ * major N (addr X t)) fun t _ => by simpa using l.norm_le _, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (by simpa using tail _ (sdiff_disjoint.mono_right (subset_union_left : U₀ ⊆ U))) (apply_nonneg ..)
  have g := smul_le_smul_of_nonneg_left ((le_abs_self _).trans (S.abs_bias_le 0)) (apply_nonneg decay φ)
  rw [show S.scalar b T φ = S.scalar b T φ - S.scalar b U φ + ∑ t ∈ U, φ (addr X t) • err t + -∑ t ∈ U, φ (addr X t) • S.bias (N * (b + S.site t)) by
    simp only [err, smul_add, sum_add_distrib, scalar]; abel]
  grw [abs_add_le, abs_add_le, abs_neg, a, e, f, g]; exact le_of_eq (by module)

open Classical in
theorem isChebyshev : ∃ A > 0, ∀ {K : Type} [Field K] [NumberField K] {C X} (S : SmallDir n C X K), ∀ b ∈ S.members, ∀ T,
    IsChebyshev (A * (C + log⁺ (house b))) fun φ => if Covers X T φ then S.height b T φ else 0 := by
  obtain ⟨A, p, h⟩ := exists_local n
  refine ⟨max A (40 * (16 * (n + 1)) ^ n), by positivity, fun {K _ _ C X} S b m T => ?_⟩
  have lb := posLog_nonneg (x := house b)
  have := S.one_le_const
  refine ⟨by positivity, fun s w φ M c z q l sp => ?_⟩
  obtain ⟨D, -, d, k⟩ := h S b m T M z
  have one (a) (e : a ∈ s) : (if Covers X T (φ a) then S.height b T (φ a) else 0) ≤
      A * (C + log⁺ (house b)) * M ^ (n + 1) * decay (φ a) + deg (S.duals M (‖hat (φ a) ·‖)) := by
    split_ifs with cov
    · grw [height, div_le_iff₀ (pow_pos S.pos n), deg_mono (k _ (l a e) cov), map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, d]; exact le_of_eq (by ring)
    · exact add_nonneg (by positivity) (deg_nonneg (S.dual_nonneg fun _ => by positivity))
  have e : ∑ a ∈ s, w a * deg (S.duals M (‖hat (φ a) ·‖)) = deg (S.duals M fun ξ => ∑ a ∈ s, w a * ‖hat (φ a) ξ‖) := by
    simp only [duals, ← smul_eq_mul (w _) (deg _), ← map_smul, ← map_sum]; congr 2; ext; simp only [hat_eq]
    rw [Summable.tsum_finsetSum fun a _ => (hasSum_poisson (toComplex (φ a)) S.pos _).1.mul_left _]; simp [tsum_mul_left]
  grw [sum_le_sum fun a e => mul_le_mul_of_nonneg_left (one a e) (q a e)]
  simp only [mul_add (w _), sum_add_distrib, mul_left_comm (w _) _ (decay _), ← mul_sum]
  have := sp.nonneg
  have := sum_nonneg fun a e => mul_nonneg (q a e) (apply_nonneg decay (φ a))
  grw [e, S.deg_duals_le z sp fun _ => sum_nonneg fun a e => mul_nonneg (q a e) (norm_nonneg _), mul_add _ _ c, ← mul_assoc _ C]
  gcongr
  exacts [le_max_left .., le_max_right .., by linarith, le_self_pow₀ (mod_cast z.bot_lt) (by simp)]

theorem exists_divisor : ∃ A > 0, ∀ {K : Type} [Field K] [NumberField K] {C X} (S : SmallDir n C X K), ∀ b ∈ S.members, ∀ T, ∀ N : ℕ, N ≠ 0 →
    ∃ D ≥ 0, deg D ≤ A * (C + log⁺ (house b)) * N ^ (n + 1) * X ^ n ∧
      ∀ φ : Test (Fin n) ℝ, φ.level ∣ N → Covers X T φ → |S.scalar b T φ| ≤ cheb φ • D := by
  obtain ⟨A, p, h⟩ := exists_local n
  obtain ⟨B, q, sp⟩ := Spread.major n
  refine ⟨A + 40 * (16 * (n + 1)) ^ n * B, by positivity, fun {K _ _ C X} S b m T N z => ?_⟩
  obtain ⟨D, d, le, k⟩ := h S b m T N z
  have x := (pow_pos S.pos n).le
  have e : 0 ≤ X ^ n • S.duals N (major N) := smul_nonneg x (S.dual_nonneg fun _ => tsum_nonneg fun _ => major_nonneg ..)
  refine ⟨_, add_nonneg d e, ?_, fun φ l c => (k φ (lives l z) c).trans ?_⟩
  · grw [map_add, map_smul, smul_eq_mul, le, S.deg_duals_le z (sp N z) (major_nonneg N), show C * N ≤ (C + log⁺ (house b)) * N by grw [← posLog_nonneg, add_zero]]
    exact le_of_eq (by ring)
  rw [smul_add]
  refine add_le_add (smul_le_smul_of_nonneg_right (decay_le_cheb φ) d) (le_trans ?_ (smul_le_smul_of_nonneg_right (decay_hat_le φ) e))
  rw [smul_comm, duals, duals, ← map_smul _ (decay _)]
  exact smul_le_smul_of_nonneg_left (S.dual_mono fun a => hasSum_le (fun _ => (lives_hat l z).norm_le _) (hasSum_poisson (toComplex φ) S.pos _).1.hasSum
    (((sp N z).summable (major_nonneg N) S.one_le _).hasSum.mul_left _)) x

theorem height_le : ∃ A > 0, ∀ {K : Type} [Field K] [NumberField K] {C X} (S : SmallDir n C X K), ∀ b ∈ S.members, ∀ T, ∀ N : ℕ, N ≠ 0 →
    ∀ φ : Test (Fin n) ℝ, φ.level ∣ N → Covers X T φ → S.height b T φ ≤ A * (C + log⁺ (house b)) * N ^ (n + 1) * cheb φ := by
  obtain ⟨A, p, h⟩ := exists_divisor n
  refine ⟨A, p, fun S b m T N z φ l c => ?_⟩
  obtain ⟨D, -, d, k⟩ := h S b m T N z
  grw [height, div_le_iff₀ (pow_pos S.pos n), deg_mono (k φ l c), map_smul, smul_eq_mul, d]; exact le_of_eq (by ring)

theorem exists_inverses : ∃ A > 0, ∀ {K : Type} [Field K] [NumberField K] {C X} (S : SmallDir n C X K), ∀ b ∈ S.members, ∀ R ≥ (1 : ℝ), ∀ N : ℕ, N ≠ 0 →
    ∃ D ≥ 0, deg D ≤ A * (C + log⁺ (house b)) * (R * N) ^ (n + 1) * X ^ n ∧ ∀ t, addr X t ∈ Scalar.box n R N → |logs (b + S.site t)| ≤ D := by
  refine ⟨80 * 100 ^ n + 3, by positivity, fun S b m R r N z => ?_⟩
  obtain ⟨D, p, d, h⟩ := S.exists_cube m r z
  exact ⟨D, p, d, fun t k => let ⟨u, a, e⟩ := exists_frac z S.pos k; e ▸ h u a⟩

end SmallDir

end Grand
