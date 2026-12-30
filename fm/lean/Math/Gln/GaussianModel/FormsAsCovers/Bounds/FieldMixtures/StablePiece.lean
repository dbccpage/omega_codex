import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace FormsAsCovers.Bound.Field

open Finset

theorem exists_even {P ι : Type*} [Fintype ι] {m b : P → ℝ} {v : ι → P → ℝ} {B ε : ℝ} (m0 : ∀ p, 0 ≤ m p) (hb : ∀ p, b p ≤ B * m p)
    (hv : ∀ i p, |v i p| ≤ m p) {o : P} (big : 0 < m o) (pos : 0 < ε) :
    ∃ p, 0 < m p ∧ b o / m o - ε ≤ b p / m p ∧ ∀ q r, m p = m q + 2 * m r → b p = b q + 2 * b r → (∀ i, v i p = v i q + 2 * v i r) →
      ∀ i, |v i q / m p - m q / m p * (v i p / m p)| ≤ ε := by
  obtain ⟨δ, δ0, hδ⟩ := exists_pos_mul_lt pos (Fintype.card ι + ε ^ 2)
  have sq (p) : ∑ i, (v i p / m p) ^ 2 ≤ Fintype.card ι := (sum_le_card_nsmul _ _ 1 fun i _ => by
    rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_nonneg (m0 p)]; exact div_le_one_of_le₀ (hv i p) (m0 p)).trans (by simp)
  let f (p : {p // 0 < m p}) := b p / m p + δ * ∑ i, (v i p / m p) ^ 2
  have : Nonempty {p // 0 < m p} := ⟨o, big⟩
  have top : ∀ p, f p ≤ ⨆ p, f p := le_ciSup ⟨B + δ * Fintype.card ι, Set.forall_mem_range.2 fun p =>
    add_le_add ((div_le_iff₀ p.2).2 (hb p)) (mul_le_mul_of_nonneg_left (sq p) δ0.le)⟩
  obtain ⟨⟨p, p0⟩, near⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ p, f p) (show 0 < δ * ε ^ 2 by positivity))
  generalize (⨆ p, f p) = M at top near
  simp only [f, Subtype.forall] at top near
  refine ⟨p, p0, ?_, fun q r em eb ev i => ?_⟩
  · have : 0 ≤ δ * ∑ i, (v i o / m o) ^ 2 := by positivity
    linarith [top o big, mul_le_mul_of_nonneg_left (sq p) δ0.le]
  obtain ⟨μ, hμ⟩ : ∃ μ : ι → ℝ, ∀ i, v i p / m p = μ i := ⟨_, fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : P → ℝ, ∀ s, L s = M * m s - b s - δ * ∑ i, (2 * μ i * v i s - μ i ^ 2 * m s) := ⟨_, fun _ => rfl⟩
  have eq (s) (z : 0 < m s) : L s = m s * (M - (b s / m s + δ * ∑ i, (v i s / m s) ^ 2) + δ * ∑ i, (v i s / m s - μ i) ^ 2) := by
    have : ∑ i, (2 * μ i * v i s - μ i ^ 2 * m s) = m s * (∑ i, (v i s / m s) ^ 2 - ∑ i, (v i s / m s - μ i) ^ 2) := by
      rw [← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun i _ => by field_simp; ring
    rw [hL, this]; linear_combination mul_div_cancel₀ (b s) z.ne'
  have low (s) : δ * (m s * (v i s / m s - μ i) ^ 2) ≤ L s := by
    obtain z | z := (m0 s).eq_or_lt'
    · have k : ∀ j : ι, v j s = 0 := fun j => abs_nonpos_iff.1 (z ▸ hv j s)
      simpa [hL, z, k] using hb s
    rw [eq s z, mul_left_comm]; gcongr
    linarith [top s z, mul_le_mul_of_nonneg_left (single_le_sum (fun i _ => sq_nonneg (v i s / m s - μ i)) (mem_univ i)) δ0.le]
  have add : L p = L q + 2 * L r := by
    have : ∑ i, (2 * μ i * v i p - μ i ^ 2 * m p) = ∑ i, (2 * μ i * v i q - μ i ^ 2 * m q) + 2 * ∑ i, (2 * μ i * v i r - μ i ^ 2 * m r) := by
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by rw [ev, em]; ring
    rw [hL, hL, hL, this, em, eb]; ring
  have up : L p ≤ m p * (δ * ε ^ 2) := by
    rw [eq p p0]; gcongr; simp only [hμ] at near ⊢; simp; linarith
  have q0 := m0 q; have r0 := m0 r
  have var : m q * (v i q / m q - μ i) ^ 2 ≤ m p * ε ^ 2 := le_of_mul_le_mul_left (by linarith [low q, (low r).trans' (by positivity : (0 : ℝ) ≤ _)]) δ0
  have e : v i q = m q * (v i q / m q) := (mul_div_cancel_of_imp' fun z => by simpa [z] using hv i q).symm
  rw [hμ, show v i q / m p - m q / m p * μ i = m q * (v i q / m q - μ i) / m p by rw [mul_sub, ← e]; ring]
  refine abs_le_of_sq_le_sq ?_ pos.le
  rw [div_pow, div_le_iff₀ (by positivity)]
  linarith [mul_le_mul (show m q ≤ m p by linarith) var (by positivity) p0.le]

end FormsAsCovers.Bound.Field
