import Gln.GaussianModel.FiniteCovers.GenericPrime.Words.FamilyBounds
import Gln.GaussianModel.FiniteCovers.GenericPrime.Words.UntwistedBounds

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations GaussianFoundations.Flag Set Filter Real Entropy Isolation Matrix WordFamilyBounds
variable {L : Lin} [World L] {Z : Flow} {C : Constants L} (G : Gauss C) (F : Coef Z)

theorem eventually_ent_markVar (D a κ A : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, t ≤ log n ^ A → ∀ q ∈ window (κ * log n), ∀ c : Fin D → ℝ,
    ‖c‖ ∈ Icc (2 ^ (-(n / 8 : ℝ))) (2 ^ (n / 8 : ℝ)) → ent (markVar (n := n) t (q ^ a) c) ∈ Icc (t - 1 : ℝ) t := by
  filter_upwards [eventually_log_pow 8 A, eventually_log (16 * a * κ) (16 * a), eventually_ge_atTop 6] with n x y big t l q m c h
  have := q.2.pos
  simpa [markVar_eq, logb_pow] using ent_digit (sized_of_norm h) big (B := 2 ^ t) (pow_pos this a) (by
    rw [← logb_le_iff_le_rpow one_lt_two (by positivity), logb_mul (by positivity) (by positivity), Nat.cast_pow, logb_pow, Nat.cast_ofNat,
      logb_self_eq_one one_lt_two]
    linarith [logb_le_log (q ^ a), log_twist_le m a])

theorem exists_given_testVar (D a κ : ℕ) : ∃ K : ℕ, ∀ n ≥ 1, ∀ t ≥ K, ∀ q ∈ window (κ * log (n : ℕ)), ∀ v : Fin D → ℝ,
    |given id (testVar (n := n) (N := 2 ^ (t + extra a κ n)) (q ^ a) v) - t| ≤ K :=
  ⟨2 * a + 1 + 1, fun _ _ t _ q m v => (given_testVar_near (pow_pos q.2.pos a) v t.cast_nonneg (abs_extra_sub m a t)).trans (by simp)⟩

theorem eventually_weight_dvd {κ : ℕ} (hκ : 0 < κ) (A : ℕ) {ε : ℝ} (e : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 0 < d → log d ≤ log n ^ A →
    weight {q ∈ window (κ * log n) | q.1 ∣ d} ≤ ε := by
  filter_upwards [eventually_log_pow (exp 1 / ε) A, eventually_gt_atTop 0] with n h n0 d d0 l
  set T := {q ∈ window (κ * log n) | q.1 ∣ d}
  have a (q) (m : q ∈ T) : log q / q ≤ log q / (n / exp 1) := by
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    rw [← log_le_log_iff (by positivity) (mod_cast q.2.pos), log_div (by positivity) (by positivity), log_exp]
    linarith [(abs_le.1 (window_near (Finset.mem_filter.1 m).1)).1, le_mul_of_one_le_left (log_natCast_nonneg n) (Nat.one_le_cast.2 hκ)]
  have b : ∏ q ∈ T, q.1 ∣ d := Finset.prod_dvd_of_isRelPrime
    (fun p _ q _ h => Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes p.2 q.2).2 (Nat.Primes.coe_nat_injective.ne h))) fun _ m => (Finset.mem_filter.1 m).2
  have c := log_le_log (Nat.cast_pos.2 (Nat.pos_of_dvd_of_pos b d0)) (Nat.cast_le.2 (Nat.le_of_dvd d0 b))
  rw [Nat.cast_prod, log_prod fun q _ => mod_cast q.2.ne_zero] at c
  grw [weight, Finset.sum_le_sum a, ← Finset.sum_div, c, l, div_le_iff₀ (by positivity), ← h]
  apply le_of_eq; field_simp

theorem eventually_sizes (A k : ℕ) (r : ℝ) : ∀ᶠ p : ℕ in atTop, ∀ z : Z, |Z.pos z| ≤ log p + r →
    (∀ d : ℕ, 0 < d → log d ≤ log p ^ A → ∀ j ≤ k,
      ‖(d : ℝ) ^ j • F.form z‖ ∈ Icc (2 ^ (-((p ^ 2 : ℕ) / 16 : ℝ))) (2 ^ ((p ^ 2 : ℕ) / 16 : ℝ))) ∧
    ∀ s : ℝ, |s| ≤ 2 ^ ((p : ℝ) ^ 2 / 8) → ‖s • F.dir z‖ ≤ 2 ^ ((p ^ 2 : ℕ) / 4 : ℝ) := by
  filter_upwards [eventually_form F r, eventually_pow A k, eventually_exp 2] with p form pow big z h
  obtain ⟨⟨a, b⟩, c⟩ := form z h
  have p0 := p.cast_nonneg (α := ℝ)
  refine ⟨fun d d0 l j m => ?_, fun s l => ?_⟩
  · rw [_root_.norm_smul, norm_of_nonneg (by positivity)]
    constructor
    · grw [rpow_neg zero_le_two, ← big, ← a, ← one_le_pow₀ (Nat.one_le_cast.2 d0), one_mul]; gcongr; linarith
    · grw [pow d l j m, b, ← big, ← exp_add]; gcongr; linarith
  · grw [_root_.norm_smul, norm_eq_abs, l, c, exp_le_exp.2 (by linarith : (p : ℝ) ≤ 2 * p), big, ← rpow_add two_pos]
    exact rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith [sq_nonneg (p : ℝ)])

theorem eventually_d2_plain (κ A : ℕ) {ε : ℝ} (e : 0 < ε) : ∀ᶠ k : ℕ in atTop, ∀ r : ℝ, ∀ᶠ p : ℕ in atTop, ∀ d : ℕ, log p ≤ A * log d →
    log d ≤ log p ^ A → ∀ (M : Model G (Box F.D (p ^ 2))) (z y : Z), |Z.pos z| ≤ r → F.Near (p ^ 2) y z → ∀ q ∈ window (κ * log (p ^ 2 : ℕ)),
      d2 (markFam F M d k 0 z q) ((√(wordLen d k))⁻¹ • M.flag (markVar (wordLen d k) 1 (F.form y))) ≤ ε := by
  filter_upwards [eventually_log 0 ((8 * F.a * (2 * κ * A + 1) + 98) / ε ^ 2 + 1)] with k hk r
  filter_upwards [eventually_long A 1, eventually_pow A k, eventually_twist F.a κ, eventually_crosses F r, eventually_exp 1, eventually_ge_atTop 3,
    eventually_log 0 (F.D * F.D * ‖F.ev‖)] with p long pow twist cross big three dim d lo hi M z y u near q m
  obtain ⟨d0, one⟩ := long d lo
  have p0 := p.cast_nonneg (α := ℝ)
  have sized {y} (near) := (cross z 1 y u (by rw [Z.pos_one, abs_zero]; linarith [abs_nonneg (Z.pos z), log_natCast_nonneg p]) near).sized
  have g := gap_plain F near (sized (by simp [Coef.Near])) (sized near) (by nlinarith) (by push_cast; nlinarith [show (3 : ℝ) ≤ p from mod_cast three])
    (t := wordLen d k) (pow_pos q.2.pos F.a) (by
      grw [pow_wordLen_le d0, twist.2 q m, Nat.cast_pow, pow d hi k le_rfl, ← exp_add]
      exact (exp_le_exp.2 (by linarith)).trans (big.trans (by gcongr <;> norm_num)))
  rw [zero_mul, zero_add, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)] at hk
  have a := log_twist_le m F.a
  rw [Nat.cast_pow p, log_pow, Nat.cast_ofNat] at a
  grw [lo] at a
  have t : (8 * F.a * (2 * κ * A + 1) + 98) * log d ≤ ε ^ 2 * wordLen d k := by
    grw [hk, ← (wordLen_mem d k).1, ← log_le_logb]; nlinarith
  simp only [markFam, pow_zero, one_smul]
  exact d2_scaled M (pos_of_mul_pos_right (t.trans_lt' (by positivity)) (by positivity)) e
    ((mul_le_mul_of_nonneg_left g zero_le_two).trans (by linarith [logb_le_log (q ^ F.a), le_mul_of_one_le_right F.a.cast_nonneg one]))

theorem eventually_families (κ A : ℕ) {k j : ℕ} (l : j < k) (r : ℝ) {ε : ℝ} (e : 0 < ε) : ∀ᶠ p : ℕ in atTop, ∀ d : ℕ, log p ≤ A * log d →
    log d ≤ log p ^ A → ∀ (M : Model G (Box F.D (p ^ 2) × Fin (2 ^ (wordLen d 1 + extra F.a κ (p ^ 2))))) (s : ℝ), |s| ≤ 2 ^ ((p : ℝ) ^ 2 / 8) →
      Families ε ((k - j - 1 : ℝ) / k) (k : ℝ)⁻¹ {q | ∃ h : q.Prime, ⟨q, h⟩ ∈ window (κ * log (p ^ 2 : ℕ)) ∧ ¬q ∣ d} {z | |Z.pos z| ≤ r}
        {θ | |Z.pos θ - log p| ≤ r ∧ ∃ i : ℤ, |s * F.f θ - ((d : ℝ) ^ (j + 1))⁻¹ - i| ≤ exp (-p)}
        {θ | |Z.pos θ - log p| ≤ r ∧ ∃ i : ℤ, |s * F.f θ - i / (d : ℝ) ^ j| ≤ exp (-p)} (range M.gate)
        (markFam F (M.restrict .fst) d k j) (markFam F (M.restrict .fst) d k (j + 1)) (testFam F M d k s) := by
  filter_upwards [eventually_long A (((2 * (2 * F.a + 2) + 40) / ε ⊔ 160 / ε ^ 2) + 1), eventually_pow A k, eventually_twist F.a κ, eventually_crosses F r,
    eventually_exp 2, eventually_sizes F A k r, eventually_ge_atTop 16] with p long pow twist cross big sizes p16 d lo hi M s small
  obtain ⟨d0, t⟩ := long d lo
  have p1 : (16 : ℝ) ≤ p := mod_cast p16
  have p0 := log_natCast_nonneg p
  replace t : (2 * (2 * F.a + 2) + 40) / ε ⊔ 160 / ε ^ 2 ≤ wordLen d k := by
    grw [← (wordLen_mem d k).1, ← log_le_logb, ← Nat.one_le_cast.2 l.pos]; linarith
  have H : exp (p / 5) ^ 5 = exp p := by rw [← exp_nat_mul]; ring_nf
  have half : exp (p / 10) ≤ exp (p / 5) := by gcongr; norm_num
  have root : (2 : ℝ) ^ ((p ^ 2 : ℕ) / 16 : ℝ) ≤ 2 ^ ((p ^ 2 : ℕ) / 8 : ℝ) := by gcongr <;> norm_num
  refine Moderate.families (H := exp (p / 5)) (K := 2 * F.a + 2) ?_ M l e (by positivity) ((div_le_iff₀' e).1 (le_sup_left.trans t))
    ((div_le_iff₀' (by positivity)).1 (le_sup_right.trans t)) (fun _ h => by rw [H, ← exp_neg]; exact h.2) fun _ h => by rw [H, ← exp_neg]; exact h.2
  exact {
    big := by nlinarith
    two := by linarith [add_one_le_exp (p / 5)]
    level := by grw [H, ← root, ← big, two_mul, exp_add]; gcongr; linarith [add_one_le_exp p]
    pos := d0
    pow_le i m := (pow d hi i m).trans half
    card_le := by
      grw [pow_add, pow_wordLen_le d0]; push_cast
      grw [pow d hi 1 l.pos, twist.1, ← exp_add]; gcongr; linarith
    small := by simpa using small
    twist := fun _ ⟨h, m, _⟩ => ⟨pow_pos h.pos _, (twist.2 _ m).trans half⟩
    coprime := fun _ ⟨h, _, m⟩ => (h.coprime_iff_not_dvd.2 m).symm.pow_right _
    length := fun _ ⟨h, m, _⟩ => by
      obtain ⟨a, b⟩ := abs_le.1 (abs_extra_sub m F.a (wordLen d 1))
      obtain ⟨x, y⟩ := wordLen_mem d 1
      rw [Nat.cast_one] at x y
      exact abs_le.2 ⟨by linarith, by linarith⟩
    sized z u i m := sized_of_norm (Icc_subset_Icc (by gcongr <;> norm_num) root ((sizes z (le_add_of_nonneg_of_le p0 u)).1 d d0 hi i m))
    crosses z u θ v := cross z θ z u (by linarith [(v.elim (·.1) (·.1) : |Z.pos θ - log p| ≤ r), abs_sub_abs_le_abs_sub (Z.pos θ) (log p), abs_of_nonneg p0]) (by simp [Coef.Near]) }

end FiniteCoverTheory.Generic
