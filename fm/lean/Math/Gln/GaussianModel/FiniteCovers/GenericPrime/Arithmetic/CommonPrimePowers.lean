import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Integrality.Sweeps
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Jumps.Heights
import Gln.GaussianModel.Foundations.Zeros.RiemannZeta.Mertens

noncomputable section
namespace FiniteCoverTheory.Generic.PrimeWeightArithmetic
open GaussianFoundations Isolation Integers Jumps Finset Real Filter
open scoped Classical

def weight (T : Finset Nat.Primes) : ℝ := ∑ q ∈ T, log q / q

def below (X : ℝ) : Finset Nat.Primes := (finite_log_le X).toFinset

@[simp] theorem mem_below {X q} : q ∈ below X ↔ log q ≤ X := Set.Finite.mem_toFinset _

theorem weight_nonneg (T) : 0 ≤ weight T := by unfold weight; positivity

theorem weight_mono {T U} (h : T ⊆ U) : weight T ≤ weight U := sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

theorem weight_union (T U) : weight (T ∪ U) ≤ weight T + weight U :=
  (le_add_of_nonneg_right (weight_nonneg (T ∩ U))).trans_eq sum_union_inter

theorem weight_below : ∀ᶠ X in atTop, weight (below (2 * X)) ≤ 3 * X := by
  obtain ⟨C, h⟩ := Zeros.mertens_primes
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop 0] with X l pos
  have b := (abs_le.1 (h (exp (2 * X)) (one_le_exp (by positivity)))).2
  rw [log_exp] at b
  refine le_trans (b := ∑ p ∈ Ioc 0 ⌊exp (2 * X)⌋₊ with p.Prime, log p / p) ?_ (by linarith)
  refine (sum_image (f := fun n : ℕ => log n / n) Nat.Primes.coe_nat_injective.injOn).ge.trans
    (sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun q m => ?_) fun _ _ _ => by positivity)
  exact mem_filter.2 ⟨mem_Ioc.2 ⟨q.2.pos, Nat.le_floor ((log_le_iff_le_exp (mod_cast q.2.pos)).1 (mem_below.1 m))⟩, q.2⟩

theorem weight_sparse {A} (h : Sparse A) (r : ℝ) : ∀ᶠ X in atTop, ∃ T, weight T ≤ X⁻¹ ∧ ∀ q ∈ A, |log q - X| ≤ r → q ∈ T := by
  filter_upwards [sparse_le h, eventually_ge_atTop r, eventually_gt_atTop 0, pow_lt_exp (2 * exp r) 2 two_pos] with X few l pos big
  refine ⟨{q ∈ below (2 * X) | q ∈ A ∧ X - r ≤ log q}, ?_, fun q m a => ?_⟩
  swap; exact mem_filter.2 ⟨mem_below.2 (by linarith [(abs_le.1 a).2]), m, by linarith [(abs_le.1 a).1]⟩
  refine (sum_le_card_nsmul _ _ (2 * X / exp (X - r)) fun q m => ?_).trans ?_
  · simp only [mem_filter, mem_below] at m
    exact div_le_div₀ (by positivity) m.1 (exp_pos _) ((le_log_iff_exp_le (mod_cast q.2.pos)).1 m.2.2)
  rw [nsmul_eq_mul, ← Set.ncard_coe_finset]
  calc _ ≤ exp (X / 2) * (2 * X / exp (X - r)) := by
        gcongr; exact (count_mono _ (fun _ m => m.2) fun q m => by simp at m; exact ⟨m.2.1, m.1⟩).trans few
    _ = 2 * exp r * X ^ 2 / exp (X / 2) * X⁻¹ := by
      rw [show X - r = X / 2 + X / 2 - r by ring, exp_sub, exp_add]; field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (exp_pos _)).2 big.le)

theorem partDvd_of_primes {d n D : ℕ} (h : ∀ p, p.Prime → p ∣ d → ¬p ^ (D.factorization p + 1) ∣ n) : PartDvd d n D := by
  obtain ⟨e, f, co, a, b⟩ := Nat.exists_coprime n D
  generalize n.gcd D = c at a b
  refine ⟨e, Nat.coprime_iff_isRelPrime.1 (Nat.coprime_of_dvd fun p k x y => h p k y ?_), f, by rw [a, b]; ring⟩
  rw [a, pow_succ']
  exact mul_dvd_mul x (((co.coprime_dvd_left x).pow_left _).dvd_of_dvd_mul_left (b ▸ Nat.ordProj_dvd D p))

theorem card_primeFactors_le {d : ℕ} (h : 0 < d) : #d.primeFactors ≤ 2 * log d := by
  have a := card_nsmul_le_sum d.primeFactors (fun p : ℕ => log p) _ fun p m => log_prime_ge ⟨p, Nat.prime_of_mem_primeFactors m⟩
  have pos (p) (m : p ∈ d.primeFactors) : (0 : ℝ) < p := mod_cast Nat.pos_of_mem_primeFactors m
  have b : log (∏ p ∈ d.primeFactors, (p : ℝ)) ≤ log d :=
    log_le_log (prod_pos pos) (by rw [← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd h d.prod_primeFactors_dvd)
  rw [log_prod fun p m => (pos p m).ne'] at b
  rw [nsmul_eq_mul] at a; linarith

theorem sum_log_primePow {n : ℕ} (pos : 0 < n) {s : Finset ℕ} (h : ∀ m ∈ s, IsPrimePow m ∧ m ∣ n) : ∑ m ∈ s, log m ≤ 2 * log n ^ 2 := calc
  _ ≤ ∑ m ∈ s, 2 * log n * ArithmeticFunction.vonMangoldt m := sum_le_sum fun m k => by
    obtain ⟨a, b⟩ := h m k
    have : log m ≤ log n := log_le_log (mod_cast a.pos) (mod_cast Nat.le_of_dvd pos b)
    have half : 1 / 2 ≤ log m.minFac := log_prime_ge ⟨_, Nat.minFac_prime a.ne_one⟩
    rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_left a]; nlinarith [log_natCast_nonneg n]
  _ ≤ ∑ m ∈ n.divisors, 2 * log n * ArithmeticFunction.vonMangoldt m :=
    sum_le_sum_of_subset_of_nonneg (fun m k => Nat.mem_divisors.2 ⟨(h m k).2, pos.ne'⟩) fun _ _ _ =>
      mul_nonneg (by positivity) ArithmeticFunction.vonMangoldt_nonneg
  _ = _ := by rw [← mul_sum, ArithmeticFunction.vonMangoldt_sum]; ring

variable (N : Nat.Primes → ℕ) (B : ℕ)

def powers (X : ℝ) : Finset ℕ := {m ∈ (∏ q ∈ below (2 * X), N q).divisors | IsPrimePow m ∧ 1 ≤ X ^ B * weight {q ∈ below (2 * X) | m ∣ N q}}

def common (X : ℝ) : ℕ := (powers N B X).lcm id

theorem common_pos (X) : 0 < common N B X := Nat.pos_of_ne_zero (by simp [common, Finset.lcm_eq_zero_iff, powers])

variable {N B} (pos : ∀ q, 0 < N q)
include pos

theorem dvd_common {X m} (p : IsPrimePow m) (h : 1 ≤ X ^ B * weight {q ∈ below (2 * X) | m ∣ N q}) : m ∣ common N B X := by
  obtain ⟨q, k⟩ := nonempty_of_sum_ne_zero (right_ne_zero_of_mul (one_pos.trans_le h).ne')
  rw [mem_filter] at k
  exact dvd_lcm (f := id) (mem_filter.2 ⟨Nat.mem_divisors.2 ⟨k.2.trans (dvd_prod_of_mem _ k.1), (prod_pos fun q _ => pos q).ne'⟩, p, h⟩)

theorem common_dvd {X Y : ℝ} (x : 0 ≤ X) (l : X ≤ Y) : common N B X ∣ common N B Y := Finset.lcm_dvd fun m k => by
  obtain ⟨-, p, h⟩ := mem_filter.1 k
  refine dvd_common pos p (h.trans (mul_le_mul (by gcongr) (weight_mono ?_) (weight_nonneg _) (pow_nonneg (x.trans l) _)))
  exact filter_subset_filter _ fun q m => mem_below.2 (by linarith [mem_below.1 m])

theorem log_common_le {A : ℕ} (h : ∀ᶠ X in atTop, ∀ q : Nat.Primes, log q ≤ 2 * X → log (N q) ≤ X ^ A) :
    ∀ᶠ X in atTop, log (common N B X) ≤ X ^ (B + 2 * A + 2) := by
  filter_upwards [h, weight_below, eventually_ge_atTop 6] with X h w l
  have p (m) (k : m ∈ powers N B X) := (mem_filter.1 k).2
  calc _ ≤ log (∏ m ∈ powers N B X, m : ℕ) := log_le_log (mod_cast common_pos ..) <|
        Nat.cast_le.2 (Nat.le_of_dvd (prod_pos fun m k => (p m k).1.pos) (lcm_dvd_prod _ id))
    _ = ∑ m ∈ powers N B X, log m := by rw [Nat.cast_prod, log_prod fun m k => mod_cast (p m k).1.ne_zero]
    _ ≤ ∑ m ∈ powers N B X, X ^ B * weight {q ∈ below (2 * X) | m ∣ N q} * log m :=
      sum_le_sum fun m k => le_mul_of_one_le_left (by positivity) (p m k).2
    _ = X ^ B * ∑ q ∈ below (2 * X), log q / q * ∑ m ∈ powers N B X with m ∣ N q, log m := by
      simp only [weight, sum_filter, mul_sum, sum_mul]; rw [sum_comm]; simp [mul_assoc]
    _ ≤ X ^ B * ∑ q ∈ below (2 * X), log q / q * (2 * (X ^ A) ^ 2) := by
      gcongr with q m
      refine (sum_log_primePow (pos q) fun m k => ⟨(p m (mem_filter.1 k).1).1, (mem_filter.1 k).2⟩).trans ?_
      gcongr; exact h q (mem_below.1 m)
    _ ≤ X ^ B * (X / 2 * X * (2 * (X ^ A) ^ 2)) := by rw [← sum_mul]; gcongr; exact w.trans (by nlinarith)
    _ = _ := by ring

theorem exists_small_set_partDvd_common {X : ℝ} (x : 0 ≤ X) {d : ℕ} (d0 : 0 < d) :
    ∃ T, X ^ B * weight T ≤ 2 * log d ∧ ∀ q ∉ T, log q ≤ 2 * X → PartDvd d (N q) (common N B X) := by
  let U (p : ℕ) := {q ∈ below (2 * X) | p ^ ((common N B X).factorization p + 1) ∣ N q}
  refine ⟨d.primeFactors.sup U, le_trans ?_ (card_primeFactors_le d0), fun q no l => partDvd_of_primes fun p k a b => no ?_⟩
  swap; exact mem_sup.2 ⟨p, Nat.mem_primeFactors.2 ⟨k, a, d0.ne'⟩, mem_filter.2 ⟨mem_below.2 l, b⟩⟩
  refine (mul_le_mul_of_nonneg_left (apply_sup_le_sum (f := weight) rfl (weight_union _ _) _) (by positivity)).trans ?_
  rw [mul_sum, cast_card]
  refine sum_le_sum fun p m => le_of_not_ge fun l => ?_
  have k := Nat.prime_of_mem_primeFactors m
  exact Nat.pow_succ_factorization_not_dvd (common_pos N B X).ne' k (dvd_common pos (k.isPrimePow.pow (by omega)) l)

end FiniteCoverTheory.Generic.PrimeWeightArithmetic
