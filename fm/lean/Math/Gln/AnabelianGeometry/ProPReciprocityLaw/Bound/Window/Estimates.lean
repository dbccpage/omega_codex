import Mathlib

set_option autoImplicit false

open Real

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Window

theorem le_of_forall_copies {C h ε g n k t y l : ℝ} (hC : 0 ≤ C) (hh : 0 ≤ h) (hg : 0 < g)
    (hn : 0 < n) (hk : 0 ≤ k) (ht : 1 ≤ t) (hy : y ≤ k) (hl : 0 ≤ l) (h₁ : 3 * n * t ≤ ε * g)
    (h₂ : (4 * C + 2) * (h + 1 + log (1 + k * g)) ≤ ε * t)
    (key : ∀ D : ℕ, (t + 2) * log 2 * (D * n) ≤ (1 - ε) * g →
      t * log 2 * (D * n) * y ≤ g * l + (h + C + C * log (2 * (D * n * k) + 2)) * (D * n * k)) :
    y - 4 * ε * k ≤ l := by
  have l₁ : 1 / 2 < log 2 := by linarith [log_two_gt_d9]
  have l₂ : log 2 < 1 := by linarith [log_two_lt_d9]
  have hΛ : 0 ≤ log (1 + k * g) := log_nonneg (le_add_of_nonneg_right (by positivity))
  have hCh := mul_nonneg hC hh
  have hCΛ := mul_nonneg hC hΛ
  have hεt : 2 ≤ ε * t := by linarith
  have hε : 0 < ε := pos_of_mul_pos_left (two_pos.trans_le hεt) (by positivity)
  by_contra! bad
  have hε₁ : ε ≤ 1 / 4 := le_of_not_gt fun e => by linarith [mul_le_mul_of_nonneg_right e.le hk]
  have hu : 0 < (t + 2) * log 2 * n := by positivity
  obtain ⟨D, D₁, D₂⟩ : ∃ D : ℕ, D * ((t + 2) * log 2 * n) ≤ (1 - ε) * g ∧
      (1 - ε) * g < (D + 1) * ((t + 2) * log 2 * n) :=
    ⟨_, (le_div_iff₀ hu).1 (Nat.floor_le (div_nonneg (mul_nonneg (by linarith) hg.le) hu.le)),
      (div_lt_iff₀ hu).1 (Nat.lt_floor_add_one _)⟩
  specialize key D (by linarith)
  have hX : 0 ≤ D * n := by positivity
  have hεg := mul_pos hε hg
  have hXg : D * n ≤ g := by
    have : 1 ≤ (t + 2) * log 2 := by linarith [mul_le_mul_of_nonneg_right ht (log_nonneg one_le_two)]
    linarith [mul_le_mul_of_nonneg_left this hX]
  have hlog : log (2 * (D * n * k) + 2) ≤ 1 + log (1 + k * g) := by
    refine (log_le_log (y := 2 * (1 + k * g)) (by positivity)
      (by linarith [mul_le_mul_of_nonneg_right hXg hk])).trans ?_
    rw [log_mul two_ne_zero (by positivity)]
    linarith
  have herr : h + C + C * log (2 * (D * n * k) + 2) ≤ ε * t * log 2 := by
    linarith [mul_le_mul_of_nonneg_left hlog hC,
      mul_le_mul_of_nonneg_left l₁.le (by positivity : 0 ≤ ε * t)]
  have hone : (t + 2) * log 2 * n ≤ 3 * t * 1 * n := by gcongr; linarith
  have hmain : (1 - 3 * ε) * g ≤ t * log 2 * (D * n) := by
    have hlX : 0 ≤ log 2 * (D * n) := by positivity
    linarith [mul_le_mul_of_nonneg_right hεt hlX, mul_le_mul_of_nonneg_left D₁ hε.le,
      mul_nonneg hε.le hlX, mul_pos hε hεg]
  have hεk := mul_nonneg hε.le hk
  linarith [mul_le_mul_of_nonneg_right herr (mul_nonneg hX hk),
    mul_le_mul_of_nonneg_right hmain (by linarith : 0 ≤ y - ε * k),
    mul_le_mul_of_nonneg_left hy hεg.le, mul_nonneg hεg.le hεk, mul_lt_mul_of_pos_left bad hg]

theorem log_one_add_mul_le {k g : ℝ} (hk : 1 ≤ k) (hg : 1 / 2 ≤ g) :
    log (1 + k * g) ≤ 3 + log k + log g := by
  refine (log_le_log (y := 3 * k * g) (by positivity) (by nlinarith)).trans ?_
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  linarith [log_le_self (x := 3) (by positivity)]

theorem mul_two_pow_le_exp {C : ℝ} {H : ℕ} (hC : C ≤ H) (hH : (2 : ℝ) ≤ H) :
    C * 2 ^ H ^ 3 ≤ exp ((H : ℝ) ^ 4) := by
  have h : (H : ℝ) ≤ H ^ 3 := le_self_pow₀ (by linarith) (by simp)
  calc _ ≤ exp H * exp 1 ^ H ^ 3 := by gcongr <;> linarith [add_one_le_exp H, add_one_le_exp 1]
    _ ≤ _ := by
      rw [exp_one_pow, ← exp_add, exp_le_exp, Nat.cast_pow]
      nlinarith

theorem parameters_le {C C' H δ n g h : ℝ} (hC : 1 ≤ C) (hH : 1 ≤ H) (hn : 0 ≤ n)
    (h₁ : 2 * C ≤ δ * H) (h₂ : C * C' ≤ δ * H) (hg : H ^ 10 * n ≤ 2 * g) (hh : h ≤ C' * H) :
    (H ^ 2)⁻¹ ≤ δ / H ∧ C * n * H ^ 3 ≤ δ / H * g ∧ C * h ≤ δ / H * H ^ 3 := by
  have hδ : 0 < δ := pos_of_mul_pos_left (b := H) (by linarith) (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linarith
  · calc _ = 2 * C * n * H ^ 3 / 2 := by ring
      _ ≤ δ * H * n * H ^ 8 / 2 := by gcongr ?_ * _ * H ^ ?_ / _; simp
      _ = δ / H * (H ^ 10 * n / 2) := by field_simp
      _ ≤ _ := by gcongr; linarith
  · calc _ ≤ C * (C' * H) := by gcongr
      _ ≤ δ * H * H := by rw [← mul_assoc]; gcongr ?_ * _
      _ = _ := by field_simp

theorem length_le_of_rank_nullity {i k n ε C β T E R u Y Y₀ : ℝ} (hi : 0 < i) (hk : 0 < k)
    (hn : 0 < n) (hε : 0 ≤ ε) (hC : i ≤ C * k) (hβ : β ≤ ε * n) (h₁ : T + E + R ≤ u + k)
    (h₂ : (1 - ε) * k ≤ R) (h₃ : n * u - i * β ≤ Y + Y₀) (h₄ : (i * n)⁻¹ * Y₀ - i⁻¹ * E ≤ ε) :
    k⁻¹ * T ≤ (k * n)⁻¹ * Y + (2 * C + 1) * ε := by
  field_simp at h₄ ⊢
  linarith [mul_le_mul_of_nonneg_left h₁ hn.le, mul_le_mul_of_nonneg_left h₂ hn.le,
    mul_le_mul_of_nonneg_left hβ hi.le, mul_le_mul_of_nonneg_left hC (mul_nonneg hn.le hε)]

theorem log_pow_bounds {p r f : ℕ} (hp : 2 ≤ p) (hr : 0 < r) (hf : 0 < f) :
    r ≤ 2 * log (p ^ (r * f) : ℕ) ∧ log (log (p ^ (r * f) : ℕ)) ≤ log r + log f + p := by
  have h : 1 / 2 ≤ log p := by
    linarith [log_two_gt_d9, log_le_log two_pos (by exact_mod_cast hp : (2 : ℝ) ≤ p)]
  have f₁ : (1 : ℝ) ≤ f := Nat.one_le_cast.2 hf
  rw [Nat.cast_pow, log_pow, Nat.cast_mul, log_mul (by positivity) (by linarith),
    log_mul (by positivity) (by positivity)]
  refine ⟨?_, by linarith [log_le_self (log_natCast_nonneg p), log_le_self p.cast_nonneg]⟩
  calc (r : ℝ) = 2 * (r * 1 * (1 / 2)) := by ring
    _ ≤ _ := by gcongr

def NearlyUnit {O : Type} [CommRing O] (η : ℝ) (z : O) : Prop :=
  ∀ (Ω : Type) [Fintype Ω], (1 - η) * Fintype.card Ω * log (Nat.card O) ≤
    log (Nat.card (Set.range fun y : Ω → O => z • y))

theorem NearlyUnit.mono {O : Type} [CommRing O] {η η' : ℝ} {z : O} (h : NearlyUnit η z)
    (hη : η ≤ η') : NearlyUnit η' z := fun Ω _ => le_trans (by gcongr) (h Ω)

open NumberField in
theorem exists_house_le (K : Type) [Field K] [NumberField K] : ∃ C : ℝ,
    ∀ (c : Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℤ) (t : ℕ), (∀ z, |c z| ≤ 2 ^ t) →
      ∀ σ : K →+* ℂ, ‖σ (∑ z, c z • RingOfIntegers.basis K z : 𝓞 K)‖ ≤ C * 2 ^ t := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun σ : K →+* ℂ => ∑ z, ‖σ (RingOfIntegers.basis K z)‖
  refine ⟨C, fun c t hc σ => le_trans ?_ (mul_le_mul_of_nonneg_right (hC σ) (by positivity))⟩
  simp only [RingOfIntegers.coe_eq_algebraMap, map_sum, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun z _ => ?_
  rw [map_zsmul, map_zsmul, zsmul_eq_mul, norm_mul, mul_comm, Complex.norm_intCast]
  gcongr
  exact_mod_cast hc z

end MainClauses.AnabelianReciprocity.ProP.Bound.Window
