import Mathlib

noncomputable section

namespace Grand.Weil

open NumberField IsDedekindDomain Module Real Finset

variable (K : Type) [Field K] [NumberField K]

abbrev Place := (K →+* ℂ) ⊕ HeightOneSpectrum (𝓞 K)

abbrev Divisor := Place K →₀ ℝ

variable {K} {x y : K} {D E : Divisor K} {v : Place K} {𝔭 : HeightOneSpectrum (𝓞 K)} {m : ℕ} {c : ℝ}

def abv : Place K → AbsoluteValue K ℝ := Sum.elim (place ·) (NumberField.HeightOneSpectrum.adicAbv K ·)

@[simp] theorem abv_inl (σ : K →+* ℂ) (x : K) : abv (.inl σ) x = ‖σ x‖ := rfl

theorem abv_inr (𝔭) : abv (.inr 𝔭) = NumberField.HeightOneSpectrum.adicAbv K 𝔭 := rfl

theorem ultra (𝔭 : HeightOneSpectrum (𝓞 K)) : IsNonarchimedean (abv (.inr 𝔭)) := NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K 𝔭

theorem abv_int_le (𝔭) (m : ℤ) : abv (.inr 𝔭) (m : K) ≤ 1 := NumberField.HeightOneSpectrum.adicAbv_intCast_le_one K 𝔭 m

theorem abv_nat_le (𝔭) (m : ℕ) : abv (.inr 𝔭) (m : K) ≤ 1 := by simpa using abv_int_le 𝔭 m

theorem finitePlace_eq (𝔭) (x : K) : FinitePlace.equivHeightOneSpectrum.symm 𝔭 x = abv (.inr 𝔭) x := by
  simp only [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding, abv_inr]

def logs (x : K) : Divisor K := .ofSupportFinite (fun v => log (abv v x)) <| by
  obtain rfl | n := eq_or_ne x 0
  · simp
  refine ((Set.finite_range Sum.inl).union (((FinitePlace.hasFiniteMulSupport n).preimage
    FinitePlace.equivHeightOneSpectrum.symm.injective.injOn).image Sum.inr)).subset ?_
  rintro (σ | 𝔭) h
  · simp
  exact .inr ⟨𝔭, fun e => h (by simp only [finitePlace_eq] at e; simp [e]), rfl⟩

theorem logs_apply (x : K) (v) : logs x v = log (abv v x) := rfl

@[simp] theorem logs_zero : logs (0 : K) = 0 := by ext; simp [logs_apply]

@[simp] theorem logs_one : logs (1 : K) = 0 := by ext; simp [logs_apply]

@[simp] theorem logs_neg (x : K) : logs (-x) = logs x := by ext; simp [logs_apply]

@[simp] theorem logs_inv (x : K) : logs x⁻¹ = -logs x := by ext; simp [logs_apply]

@[simp] theorem logs_pow (x : K) (k : ℕ) : logs (x ^ k) = (k : ℝ) • logs x := by ext; simp [logs_apply]

theorem logs_mul (a : x ≠ 0) (b : y ≠ 0) : logs (x * y) = logs x + logs y := by ext; simp [logs_apply, log_mul, a, b]

theorem logs_prod {β : Type*} {s : Finset β} {x : β → K} (h : ∀ a ∈ s, x a ≠ 0) : logs (∏ a ∈ s, x a) = ∑ a ∈ s, logs (x a) := by
  ext v; simpa [logs_apply] using log_prod fun a m => (abv v).ne_zero (h a m)

theorem abv_le_exp : abv v x ≤ exp c ↔ (x ≠ 0 → logs x v ≤ c) := by
  obtain rfl | n := eq_or_ne x 0
  · simp [exp_nonneg]
  simp [n, logs_apply, log_le_iff_le_exp ((abv v).pos n)]

@[simp] theorem abs_apply (D : Divisor K) (v) : |D| v = |D v| := rfl

def Divisor.times (D : Divisor K) (f : Place K → ℝ) : Divisor K := .onFinset D.support (fun v => D v * f v) (by simp +contextual)

@[simp] theorem times_apply (D : Divisor K) (f v) : D.times f v = D v * f v := rfl

def deg : Divisor K →ₗ[ℝ] ℝ := (finrank ℚ K : ℝ)⁻¹ • Finsupp.lsum ℝ fun _ => .id

theorem deg_eq_sum {s : Finset (Place K)} (h : ∀ v, D v ≠ 0 → v ∈ s) : deg D = (∑ v ∈ s, D v) / finrank ℚ K := by
  simp [deg, D.sum_of_support_subset (s := s) (fun v m => h v (by simpa using m)), inv_mul_eq_div]

theorem deg_times (D : Divisor K) (f) : deg (D.times f) = ∑ v ∈ D.support, D v / finrank ℚ K * f v := by
  rw [deg_eq_sum (s := D.support) (by simp +contextual), sum_div]; simp [div_mul_eq_mul_div]

theorem deg_nonneg (h : 0 ≤ D) : 0 ≤ deg D := by
  rw [deg_eq_sum (s := D.support) (by simp)]; exact div_nonneg (sum_nonneg fun v _ => h v) (by simp)

theorem deg_mono (h : D ≤ E) : deg D ≤ deg E := by simpa using deg_nonneg (sub_nonneg.2 h)

@[simp] theorem deg_logs (x : K) : deg (logs x) = 0 := by
  obtain rfl | n := eq_or_ne x 0
  · simp
  have a : ∏ σ : K →+* ℂ, ‖σ x‖ = |Algebra.norm ℚ x| := by
    rw [← (RingHom.equivRatAlgHom K ℂ).symm.prod_comp]
    simpa using! (congrArg norm (Algebra.norm_eq_prod_embeddings ℚ ℂ x)).symm
  have b := FinitePlace.prod_eq_inv_abs_norm n
  rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm] at b
  simp only [finitePlace_eq] at b
  rw [finprod_eq_prod_of_mulSupport_subset (s := (logs x).support.toRight) _ fun 𝔭 h =>
    mem_toRight.2 (Finsupp.mem_support_iff.2 (log_ne_zero_of_pos_of_ne_one ((abv _).pos n) h))] at b
  rw [deg_eq_sum (s := univ.disjSum (logs x).support.toRight) (by simp), sum_disjSum]
  simp only [logs_apply]
  rw [← log_prod (by simp [n]), ← log_prod (by simp [n]), b]
  simp [a]

theorem deg_abs (D : Divisor K) : deg |D| = 2 * deg (D ⊔ 0) - deg D := by
  rw [show |D| = (2 : ℝ) • (D ⊔ 0) - D by ext; simp; grind]; simp

theorem deg_abs_le (h : D ≤ E) (p : 0 ≤ E) : deg |D| ≤ 2 * deg E - deg D := by linarith [deg_abs D, deg_mono (sup_le h p)]

theorem deg_abs_nonneg (D : Divisor K) : 0 ≤ deg |D| := deg_nonneg (abs_nonneg D)

theorem deg_abs_add (D E : Divisor K) : deg |D + E| ≤ deg |D| + deg |E| := by simpa using deg_mono (abs_add_le D E)

theorem deg_abs_smul (c : ℝ) (D : Divisor K) : deg |c • D| = |c| * deg |D| := by rw [show |c • D| = |c| • |D| by ext; simp]; simp

theorem abs_sum_le {β : Type*} (s : Finset β) (w : β → ℝ) (D : β → Divisor K) : |∑ a ∈ s, w a • D a| ≤ ∑ a ∈ s, |w a| • |D a| :=
  fun v => by simpa using abs_sum_le_sum_abs (fun a => w a * D a v) s

variable (K) in
def infty : Divisor K := .onFinset (univ.disjSum ∅) (Sum.elim 1 0) (by simp)

@[simp] theorem infty_inl (σ) : infty K (.inl σ) = 1 := rfl

@[simp] theorem infty_inr (𝔭) : infty K (.inr 𝔭) = 0 := rfl

theorem infty_nonneg : 0 ≤ infty K := by rintro (_ | _) <;> simp

@[simp] theorem deg_infty : deg (infty K) = 1 := by
  rw [deg_eq_sum (s := univ.disjSum ∅) (by simp), sum_disjSum]; simp [Embeddings.card, finrank_pos.ne']

def char : Place K → ℕ := Sum.elim 1 fun 𝔭 => ringChar (𝓞 K ⧸ 𝔭.asIdeal)

@[simp] theorem char_inl (σ : K →+* ℂ) : char (.inl σ) = 1 := rfl

theorem char_prime (𝔭 : HeightOneSpectrum (𝓞 K)) : (char (.inr 𝔭)).Prime :=
  have := 𝔭.asIdeal.finiteQuotientOfFreeOfNeBot 𝔭.ne_bot
  CharP.char_is_prime (𝓞 K ⧸ 𝔭.asIdeal) (ringChar (𝓞 K ⧸ 𝔭.asIdeal))

instance : Fact (char (.inr 𝔭)).Prime := ⟨char_prime 𝔭⟩

instance : NeZero (char v) := ⟨by rcases v with _ | 𝔭; exacts [one_ne_zero, (char_prime 𝔭).ne_zero]⟩

theorem char_pos (v : Place K) : (0 : ℝ) < char v := mod_cast NeZero.pos _

theorem abv_lt_one {x : 𝓞 K} : abv (.inr 𝔭) (x : K) < 1 ↔ x ∈ 𝔭.asIdeal := 𝔭.adicAbv_coe_lt_one_iff _ x

theorem abv_int_lt_one {m : ℤ} : abv (.inr 𝔭) (m : K) < 1 ↔ (char (.inr 𝔭) : ℤ) ∣ m := by
  have := abv_lt_one (𝔭 := 𝔭) (x := m)
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_intCast (Ideal.Quotient.mk 𝔭.asIdeal), CharP.intCast_eq_zero_iff _ (ringChar (𝓞 K ⧸ 𝔭.asIdeal))] at this
  simpa using! this

theorem abv_nat_lt_one : abv (.inr 𝔭) (m : K) < 1 ↔ char (.inr 𝔭) ∣ m := by simpa [Int.natCast_dvd_natCast] using abv_int_lt_one (𝔭 := 𝔭) (m := m)

variable (K) in
def zeros (m : ℕ) : Divisor K := log m • infty K - logs (m : K)

@[simp] theorem zeros_inl (m σ) : zeros K m (.inl σ) = 0 := by simp [zeros, logs_apply]

theorem zeros_inr (m 𝔭) : zeros K m (.inr 𝔭) = -log (abv (.inr 𝔭) (m : K)) := by simp [zeros, logs_apply]

@[simp] theorem deg_zeros (m) : deg (zeros K m) = log m := by simp [zeros]

theorem zeros_nonneg (m) : 0 ≤ zeros K m
  | .inl _ => by simp
  | .inr 𝔭 => by simpa [zeros_inr] using log_nonpos (by simp) (abv_nat_le 𝔭 m)

theorem char_eq_of_zeros (p : m.Prime) (h : zeros K m v ≠ 0) : char v = m := by
  rcases v with _ | 𝔭
  · simp at h
  exact (Nat.prime_dvd_prime_iff_eq (char_prime 𝔭) p).1 (abv_nat_lt_one.1 ((abv_nat_le 𝔭 m).lt_of_ne fun e => h (by simp [zeros_inr, e])))

variable (K) in
def primes (r : ℝ) : Divisor K := ∑ p ∈ Ioc 0 ⌊r⌋₊ with p.Prime, zeros K p

theorem primes_apply (r : ℝ) (v) : primes K r v = if (char v : ℝ) ≤ r then zeros K (char v) v else 0 := by
  rcases v with _ | 𝔭
  · simp [primes]
  have m : char (.inr 𝔭) ∈ {p ∈ Ioc 0 ⌊r⌋₊ | p.Prime} ↔ (char (.inr 𝔭) : ℝ) ≤ r := by simp [char_prime, NeZero.pos, Nat.le_floor_iff' (NeZero.ne _)]
  rw [primes, Finsupp.finsetSum_apply]
  split_ifs with h
  · exact sum_eq_single_of_mem _ (m.2 h) fun p a b => by_contra fun c => b (char_eq_of_zeros (mem_filter.1 a).2 c).symm
  · exact sum_eq_zero fun p a => by_contra fun c => h (m.1 (by rwa [char_eq_of_zeros (mem_filter.1 a).2 c]))

theorem primes_nonneg (r : ℝ) : 0 ≤ primes K r := sum_nonneg fun _ _ => zeros_nonneg _

theorem deg_primes_times (r : ℝ) (f : ℕ → ℝ) : deg ((primes K r).times fun v => f (char v)) = ∑ p ∈ Ioc 0 ⌊r⌋₊ with p.Prime, f p * log p := by
  rw [show (primes K r).times (fun v => f (char v)) = ∑ p ∈ Ioc 0 ⌊r⌋₊ with p.Prime, f p • zeros K p from ?_]
  · simp
  ext v
  simp only [times_apply, primes, Finsupp.finsetSum_apply, sum_mul, Finsupp.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun p m => ?_
  obtain h | h := eq_or_ne (zeros K p v) 0
  · simp [h]
  · rw [char_eq_of_zeros (mem_filter.1 m).2 h, mul_comm]

theorem deg_primes_le {r : ℝ} (h : 0 ≤ r) : deg (primes K r) ≤ 3 * r := by
  have : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (x := 4) (by simp)]
  simpa [primes, Chebyshev.theta] using (Chebyshev.theta_le_log4_mul_x h).trans (mul_le_mul_of_nonneg_right this h)

end Grand.Weil
