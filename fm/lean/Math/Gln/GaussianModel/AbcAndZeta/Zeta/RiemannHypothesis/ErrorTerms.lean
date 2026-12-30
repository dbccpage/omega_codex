import Gln.GaussianModel.AbcAndZeta.Zeta.ExplicitFormula.Defs
later_mathlib

open Filter Finset LSeries Mellin Real

abbrev lowerOffDiag (N : ℕ) : Finset (Fin N × Fin N) := {p | p.2 < p.1}

theorem sum_sum_eq_sum_lowerOffDiag_add {N : ℕ} (F : Fin N → Fin N → ℝ) :
    ∑ i, ∑ j, F i j = ∑ p ∈ lowerOffDiag N, (F p.1 p.2 + F p.2 p.1) + ∑ i, F i i := by
  have split (i j) : F i j = ((if j < i then F i j else 0) + if i < j then F i j else 0) +
      if j = i then F i j else 0 := by grind
  rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => split i j]
  simp only [sum_add_distrib, sum_filter, sum_ite_eq', mem_univ, ite_true, Fintype.sum_prod_type]
  rw [sum_comm (f := fun i j => if i < j then F i j else 0)]

namespace ExplicitFormula

variable {G : Type} [Fintype G] [Group G] {Λ : G → ℕ → ℝ} {q : ℝ} (hq : 1 < q)
  (hΛ : ∀ σ m, 0 ≤ Λ σ m)
include hq hΛ

theorem CastelnuovoSeveri.exists_sum_lowerOffDiag_primeError_le
    (inequality : CastelnuovoSeveri Λ q) : ∃ C ≥ 0, ∀ x ≥ log (2 * q),
    ∀ {N : ℕ} (τ : Fin N → G) {y : Fin N → ℝ}, (∀ i, 0 < y i) →
      ∑ p ∈ lowerOffDiag N,
        y p.1 * y p.2 * primeError (Λ (τ p.2 * (τ p.1)⁻¹)) q ((p.1 - p.2) * x) ≤
        C * ∑ i, y i ^ 2 * ((i + 1) * x + log N) := by
  classical
  obtain ⟨C, hC, pairing_le⟩ := inequality
  set c := 17 / 16 * (q - 1) * log q
  have c_pos : 0 < c := by positivity [sub_pos.2 hq, log_pos hq]
  refine ⟨C + c * 2, by positivity, fun x hx N τ y pos => ?_⟩
  let T : Ladder G N q := ⟨τ, x, hx⟩
  let h (i : Fin N) := y i / exp (i * x / 2)
  have h_pos (i) : 0 < h i := by positivity [pos i]
  let paired (i j) := h i * h j * T.scale j *
    ∑' n : ℕ, Λ (τ j * (τ i)⁻¹) n * autocorrelation q (n / (T.scale i / T.scale j))
  let main (i j) := c * (h i * T.scale i * h j)
  let cost := ∑ i, y i ^ 2 * T.rate i
  have y_eq (i) : y i = h i * exp (i * x / 2) := (div_mul_cancel₀ _ (exp_ne_zero _)).symm
  have entry (i j) : y i * y j * primeError (Λ (τ j * (τ i)⁻¹)) q ((i - j) * x) =
      paired i j - (main i j + main j i) := by
    rw [y_eq i, y_eq j, mul_mul_mul_comm, mul_assoc, sub_mul, exp_mul_primeError]
    simp only [paired, main, Ladder.scale]
    ring
  have nonneg (i j) : 0 ≤ paired i j := mul_nonneg (by positivity [h_pos i, h_pos j, T.scale_pos j])
    (tsum_nonneg fun n => mul_nonneg (hΛ _ n) (autocorrelation_nonneg ..))
  have square (i) : T.scale i * h i ^ 2 = y i ^ 2 := by
    rw [y_eq, mul_pow, ← exp_nat_mul, mul_comm, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
    rfl
  have degrees : c * (∑ i, h i * T.scale i) * ∑ j, h j = ∑ i, ∑ j, main i j := by
    simp only [main, ← mul_sum, sum_mul, mul_assoc]
  have all : ∑ i, ∑ j, paired i j ≤ ∑ i, ∑ j, main i j + C * cost := by
    simpa only [Ladder.PrimeSideLEDegrees, T.primeSide_trapezoidSum,
      T.degreeProduct_trapezoidSum, hq,
      ← degrees, square] using! pairing_le N T h h_pos
  have diagonal := calc ∑ i, main i i
    _ = c * ∑ i, y i ^ 2 * 1 := by
        simp only [main, ← mul_sum, ← square, sq (h _), mul_assoc, mul_left_comm (h _), mul_one]
    _ ≤ c * ∑ i, y i ^ 2 * (2 * T.rate i) := by grw [← T.one_le_two_mul_rate hq.le]
    _ = c * 2 * cost := by simp only [cost, mul_left_comm _ (2 : ℝ), ← mul_sum, mul_assoc]
  calc _ = ∑ p ∈ lowerOffDiag N, paired p.1 p.2 - ∑ i, ∑ j, main i j + ∑ i, main i i := by
        simp only [entry, sum_sum_eq_sum_lowerOffDiag_add main, sum_sub_distrib]
        ring
    _ ≤ ∑ i, ∑ j, paired i j - ∑ i, ∑ j, main i j + ∑ i, main i i := by
        grw [sum_le_univ_sum_of_nonneg fun p => nonneg .., Fintype.sum_prod_type]
    _ ≤ (C + c * 2) * cost := by linarith [all, diagonal]

theorem CastelnuovoSeveri.exists_primeError_le_linear {Q : ℕ} (hQ : (2 * q) ^ 2 ≤ Q)
    (inequality : CastelnuovoSeveri (fun σ => roughPart Q (Λ σ)) q) :
    ∃ C ≥ 0, ∀ σ, ∀ u > 0, primeError (roughPart Q (Λ σ)) q u ≤ C * u := by
  obtain ⟨C, hC, ladder⟩ := inequality.exists_sum_lowerOffDiag_primeError_le hq
    fun σ => Set.indicator_nonneg fun m _ => hΛ σ m
  refine ⟨5 * C, by positivity, fun σ u pos => ?_⟩
  obtain near | far := le_total u (log (2 * q))
  · exact (primeError_nonpos hq hQ _ near).trans (by positivity)
  have two : primeError (roughPart Q (Λ σ)) q u ≤ C * (u + log 2 + ((1 + 1) * u + log 2)) := by
    simpa [sum_filter, Fintype.sum_prod_type] using ladder u far ![σ, 1] (y := 1) (by simp)
  have log_le : log 2 ≤ u := (log_le_log two_pos (by linarith)).trans far
  grw [two, log_le]
  linarith

end ExplicitFormula
