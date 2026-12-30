import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel.Theta
open Matrix Filter Topology

variable {p : ℕ} [hp : Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n] {α β : Type*}

theorem norm_intCast_le {ι : Type*} [Fintype ι] (m : ι → ℤ) : ‖(Int.cast ∘ m : ι → ℚ_[p])‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => Padic.norm_int_le_one _

theorem norm_intCast_prime_smul {ι : Type*} [Fintype ι] (m : ι → ℤ) :
    ‖(Int.cast ∘ ((p : ℤ) • m) : ι → ℚ_[p])‖ = (p : ℝ)⁻¹ * ‖(Int.cast ∘ m : ι → ℚ_[p])‖ := by
  rw [← Padic.norm_p, ← norm_smul]
  exact congrArg _ (by ext; simp)

theorem exists_eq_prime_smul {ι : Type*} [Fintype ι] {m : ι → ℤ} (h : ‖(Int.cast ∘ m : ι → ℚ_[p])‖ < 1) :
    ∃ k : ι → ℤ, (p : ℤ) • k = m := by
  choose k hk using fun i => Padic.norm_intCast_lt_one_iff.1 ((pi_norm_lt_iff one_pos).1 h i)
  exact ⟨k, (funext hk).symm⟩

def ballMean (j : ℕ) (f : (n ⊕ n → ℚ_[p]) → ℂ) : ℂ :=
  (∑ k : n ⊕ n → Fin (p ^ j * p ^ j), f (J n ℚ_[p] *ᵥ fun i => (k i : ℕ) / p ^ j)) /
    Fintype.card (n ⊕ n → Fin (p ^ j * p ^ j))

def ballCoeff (j : ℕ) (f : (n ⊕ n → ℚ_[p]) → ℂ) (z : n ⊕ n → ℚ_[p]) : ℂ :=
  ballMean j fun y => f y * stdChar p (-pairing z y)

variable {f : (n ⊕ n → ℚ_[p]) → ℂ} {a : α → ℂ} {x : α → n ⊕ n → ℚ_[p]}

theorem norm_ballMean_le {C : ℝ} (h : ∀ y, ‖f y‖ ≤ C) (j : ℕ) : ‖ballMean j f‖ ≤ C := by
  rw [ballMean, norm_div, Complex.norm_natCast]
  refine div_le_of_le_mul₀ (by positivity) ((norm_nonneg _).trans (h 0))
    ((norm_sum_le_of_le _ fun _ _ => h _).trans_eq ?_)
  simp [mul_comm]

theorem hasSum_ballMean {g : α → (n ⊕ n → ℚ_[p]) → ℂ} (h : ∀ y, HasSum (fun i => a i * g i y) (f y))
    (j : ℕ) : HasSum (fun i => a i * ballMean j (g i)) (ballMean j f) := by
  simp only [ballMean, ← mul_div_assoc, Finset.mul_sum]
  exact (hasSum_sum fun _ _ => h _).div_const _

theorem ballMean_stdChar {j : ℕ} {z : n ⊕ n → ℚ_[p]} (hz : ‖z‖ ≤ p ^ j) :
    ballMean j (fun y => stdChar p (pairing z y)) = if ‖z‖ ≤ ((p : ℝ) ^ j)⁻¹ then 1 else 0 := by
  have h₀ := hp.out.ne_zero
  have h₁ (k : n ⊕ n → Fin (p ^ j * p ^ j)) :
      stdChar p (pairing z (J n ℚ_[p] *ᵥ fun i => (k i : ℕ) / p ^ j)) =
        ∏ i, stdChar p (z i / p ^ j) ^ (k i : ℕ) := by
    simp only [← AddChar.map_nsmul_eq_pow]
    refine Eq.trans (congrArg _ ?_) (map_sum (stdChar p).toAddMonoidHom _ Finset.univ)
    simp [pairing, J_mulVec, Finset.sum_add_distrib, mul_div_left_comm]
  have h₂ (i) : stdChar p (z i / p ^ j) = 1 ↔ ‖z i‖ ≤ ((p : ℝ) ^ j)⁻¹ := by
    rw [stdChar_eq_one_iff, norm_div, div_le_one (by simp; positivity)]
    simp
  simp only [ballMean, h₁, pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ((p : ℝ) ^ j)⁻¹), ← h₂]
  split_ifs with h
  · simp [h, h₀]
  obtain ⟨i, hi⟩ := not_forall.1 h
  rw [← Fintype.prod_sum fun i (k : Fin _) => stdChar p (z i / p ^ j) ^ (k : ℕ),
    Finset.prod_eq_zero (Finset.mem_univ i), zero_div]
  rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hi, ← AddChar.map_nsmul_eq_pow, stdChar_eq_one, sub_self, zero_div]
  rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, mul_assoc, mul_div_cancel₀ _ (by simp [h₀])]
  simpa using inv_mul_le_one_of_le₀ ((norm_le_pi_norm z i).trans hz) (by positivity)

theorem hasSum_ballCoeff (h : ∀ y, HasSum (fun i => a i * stdChar p (pairing (x i) y)) (f y)) (j : ℕ)
    (z : n ⊕ n → ℚ_[p]) :
    HasSum (fun i => a i * ballMean j fun y => stdChar p (pairing (x i - z) y)) (ballCoeff j f z) :=
  hasSum_ballMean (fun y => ((h y).mul_right _).congr_fun fun i => by
    rw [pairing_sub_left, sub_eq_add_neg, AddChar.map_add_eq_mul, mul_assoc]) j

variable (p) in
theorem tendsto_pow_prime : Tendsto (fun j => (p : ℝ) ^ j) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (mod_cast hp.out.one_lt)

open Classical in
theorem tendsto_ballCoeff (h : ∀ y, HasSum (fun i => a i * stdChar p (pairing (x i) y)) (f y))
    (z : n ⊕ n → ℚ_[p]) : Tendsto (ballCoeff · f z) atTop (𝓝 (∑' i, if x i = z then a i else 0)) := by
  simp only [← (hasSum_ballCoeff h _ z).tsum_eq]
  refine tendsto_tsum_of_dominated_convergence (h 0).summable.norm
    (fun i => tendsto_nhds_of_eventually_eq ?_) (.of_forall fun j i => ?_)
  · by_cases hi : x i = z
    · exact .of_forall fun j => by rw [ballMean_stdChar] <;> simp [hi]
    filter_upwards [(tendsto_pow_prime p).eventually_ge_atTop ‖x i - z‖,
      (tendsto_pow_prime p).inv_tendsto_atTop.eventually_lt_const (norm_sub_pos_iff.2 hi)] with j h₁ h₂
    simp [ballMean_stdChar h₁, hi, show ¬‖x i - z‖ ≤ ((p : ℝ) ^ j)⁻¹ from h₂.not_ge]
  · rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_ballMean_le (by simp) j) (norm_nonneg _)

theorem tendsto_ballCoeff_apply (h : ∀ y, HasSum (fun i => a i * stdChar p (pairing (x i) y)) (f y))
    (hx : x.Injective) (i : α) : Tendsto (ballCoeff · f (x i)) atTop (𝓝 (a i)) := by
  classical
  simpa [hx.eq_iff] using tendsto_ballCoeff h (x i)

theorem exists_eq_of_hasSum {b : β → ℂ} {z : β → n ⊕ n → ℚ_[p]}
    (ha : ∀ y, HasSum (fun i => a i * stdChar p (pairing (x i) y)) (f y))
    (hb : ∀ y, HasSum (fun k => b k * stdChar p (pairing (z k) y)) (f y)) (hx : x.Injective)
    (hz : z.Injective) (i : α) (hi : a i ≠ 0) : ∃ k, z k = x i ∧ b k = a i := by
  have H := tendsto_ballCoeff_apply ha hx i
  by_cases! h : ∃ k, z k = x i
  · exact h.imp fun k hk => ⟨hk, tendsto_nhds_unique (hk ▸ tendsto_ballCoeff_apply hb hz k) H⟩
  · exact (hi (by simpa [h] using tendsto_nhds_unique H (tendsto_ballCoeff hb _))).elim

theorem tsum_sq_le {f : (n ⊕ n → ℚ_[p]) → ℝ} {a : α → ℝ} {C : ℝ}
    (h : ∀ y, HasSum (fun i => a i * stdChar p (pairing (x i) y)) (f y)) (hx : x.Injective)
    (h₀ : ∀ y, 0 ≤ f y) (hC : ∀ y, f y ≤ C) {i₀ : α} (hi : x i₀ = 0) : ∑' i, a i ^ 2 ≤ C * a i₀ := by
  have h₁ (j) : HasSum (fun i => a i * ballCoeff j (f ·) (x i)) (ballMean j fun y => f y * f y) := by
    refine hasSum_ballMean (fun y => ?_) j
    simpa [AddChar.map_neg_eq_inv, Complex.inv_eq_conj, mul_left_comm] using
      (Complex.hasSum_conj'.2 (h y)).mul_left (f y : ℂ)
  have h₂ : Tendsto (ballMean · fun y => f y * f y) atTop (𝓝 (∑' i, a i ^ 2 : ℝ)) := by
    simp only [← (h₁ _).tsum_eq, sq, Complex.ofReal_tsum, Complex.ofReal_mul]
    refine tendsto_tsum_of_dominated_convergence ((h 0).summable.norm.mul_right C)
      (fun i => (tendsto_ballCoeff_apply h hx i).const_mul _) (.of_forall fun j i => ?_)
    rw [norm_mul, norm_mul, norm_stdChar, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_ballMean_le (by simp [abs_of_nonneg, h₀, hC]) j) (norm_nonneg _)
  refine le_of_tendsto_of_tendsto' ((Complex.continuous_re.tendsto _).comp h₂)
    (((Complex.continuous_re.tendsto _).comp (tendsto_ballCoeff_apply h hx i₀)).const_mul C) fun j => ?_
  simp only [Function.comp, ballCoeff, ballMean, Complex.div_natCast_re, Complex.re_sum, ← mul_div_assoc,
    Finset.mul_sum]
  gcongr with k
  simpa [hi, pairing] using mul_le_mul_of_nonneg_right (hC _) (h₀ _)

end MainClauses.AnabelianReciprocity.Forms.Siegel.Theta
