import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.CyclicMatrix

open Matrix Finset

noncomputable section
namespace GeneralLinearForms.Proofs₂.SimpleSupercuspidalElement

theorem r1 (p d X D E : ℝ) (hp0 : 0 < p) (hp : p < 1) (hd : 0 < d) (hD : 0 < D) (hE : 0 < E) (hX : X ≤ D) :
    p * d / E * X / d < D / E := by
  have h : p * d / E * X / d = p * X / E := by field_simp
  rw [h]
  apply div_lt_div_of_pos_right _ hE
  nlinarith

theorem r2 (p d X D E : ℝ) (hp0 : 0 < p) (hd : 0 < d) (hD : 0 < D) (hE : 0 < E) (h : X * D ≤ p) :
    d * X / (p * d / E) ≤ E / D := by
  have h1 : d * X / (p * d / E) = (X * D / p) * (E / D) := by field_simp
  rw [h1]
  calc (X * D / p) * (E / D) ≤ 1 * (E / D) := mul_le_mul_of_nonneg_right ((div_le_one hp0).2 h) (by positivity)
    _ = E / D := one_mul _

theorem inj_conj {K : Type} [NormedField K] {m : ℕ} (hm : 0 < m) {δ ϖ : K} (hδ : δ ≠ 0) (hϖ : ϖ ≠ 0) (h1 : ‖ϖ‖ < 1)
    (h2 : ∀ z : K, ‖z‖ < 1 → ‖z‖ ≤ ‖ϖ‖) (u : K) (x y : Matrix (Fin m) (Fin m) K)
    (hy : ∀ a b, y a b = cc m δ ϖ a.val * x (sh hm a) (sh hm b) / cc m δ ϖ b.val)
    (hx : ∀ a b : Fin m, if a < b then ‖x a b‖ ≤ ‖δ‖ ^ ((b.val : ℤ) - a.val) else if a = b then ‖x a b - u‖ < 1
      else ‖x a b‖ < ‖δ‖ ^ ((b.val : ℤ) - a.val)) (a b : Fin m) :
    if a < b then ‖y a b‖ ≤ ‖δ‖ ^ ((b.val : ℤ) - a.val) else if a = b then ‖y a b - u‖ < 1
      else ‖y a b‖ < ‖δ‖ ^ ((b.val : ℤ) - a.val) := by
  have hx' := hx (sh hm a) (sh hm b)
  have hd : 0 < ‖δ‖ := norm_pos_iff.2 hδ
  have hp : 0 < ‖ϖ‖ := norm_pos_iff.2 hϖ
  have ha2 := a.2
  have hb2 := b.2
  have e1 := sh_val hm a
  have e2 := sh_val hm b
  by_cases ha : a.val + 1 = m <;> by_cases hb : b.val + 1 = m
  · have hab : a = b := Fin.ext (by omega)
    subst hab
    have hy' : y a a = x (sh hm a) (sh hm a) := by
      rw [hy]; have := cc_ne (m := m) hδ hϖ a.val; field_simp
    rw [if_neg (lt_irrefl _), if_pos rfl] at hx' ⊢
    rw [hy']; exact hx'
  · rw [if_pos ha] at e1; rw [if_neg hb] at e2
    rw [if_pos (by rw [Fin.lt_def, e1, e2]; omega), e1, e2] at hx'
    rw [if_neg (by rw [Fin.lt_def]; omega), if_neg (by rw [Fin.ext_iff]; omega), hy]
    unfold cc
    rw [if_pos ha, if_neg hb]
    have e : (b.val : ℤ) - a.val = ((b.val + 1 : ℕ) : ℤ) - (m : ℕ) := by push_cast; omega
    rw [e, zpow_sub₀ hd.ne', zpow_natCast, zpow_natCast]
    simp only [norm_mul, norm_div, norm_pow]
    refine r1 _ _ _ _ _ hp h1 hd (by positivity) (by positivity) ?_
    rw [Nat.cast_zero, sub_zero, zpow_natCast] at hx'
    exact hx'
  · rw [if_neg ha] at e1; rw [if_pos hb] at e2
    rw [if_neg (by rw [Fin.lt_def, e1, e2]; omega), if_neg (by rw [Fin.ext_iff, e1, e2]; omega), e1, e2] at hx'
    rw [if_pos (by rw [Fin.lt_def]; omega), hy]
    unfold cc
    rw [if_neg ha, if_pos hb]
    have e : (b.val : ℤ) - a.val = ((m : ℕ) : ℤ) - ((a.val + 1 : ℕ) : ℤ) := by push_cast; omega
    rw [e, zpow_sub₀ hd.ne', zpow_natCast, zpow_natCast]
    simp only [norm_mul, norm_div, norm_pow]
    refine r2 _ _ _ _ _ hp hd (by positivity) (by positivity) ?_
    have h3 : ‖x (sh hm a) (sh hm b)‖ < (‖δ‖ ^ (a.val + 1))⁻¹ := by
      have e' : ((0 : ℕ) : ℤ) - ((a.val + 1 : ℕ) : ℤ) = -((a.val + 1 : ℕ) : ℤ) := by simp
      rw [e', _root_.zpow_neg, zpow_natCast] at hx'
      exact hx'
    have h4 : ‖x (sh hm a) (sh hm b) * δ ^ (a.val + 1)‖ < 1 := by
      rw [norm_mul, norm_pow]
      rw [← one_div, lt_div_iff₀ (by positivity)] at h3
      exact h3
    have h5 := h2 _ h4
    rwa [norm_mul, norm_pow] at h5
  · rw [if_neg ha] at e1; rw [if_neg hb] at e2
    have hy' : y a b = x (sh hm a) (sh hm b) := by
      rw [hy]; unfold cc; rw [if_neg ha, if_neg hb]; field_simp
    have e : ((sh hm b).val : ℤ) - (sh hm a).val = (b.val : ℤ) - a.val := by rw [e1, e2]; push_cast; ring
    have l : sh hm a < sh hm b ↔ a < b := by rw [Fin.lt_def, Fin.lt_def, e1, e2]; omega
    have q : sh hm a = sh hm b ↔ a = b := (sh_inj hm).eq_iff
    rw [hy']
    simpa only [e, l, q] using hx'

variable {K : Type} [Field K] {m : ℕ}

theorem T_eq (hm : 0 < m) {δ ϖ : K} (hδ : δ ≠ 0) (hϖ : ϖ ≠ 0) (X : Matrix (Fin m) (Fin m) K) :
    (∑ a : Fin m, ∑ b : Fin m, if 0 ≤ a.val ∧ a.val + 1 = b.val then X a b else 0) +
      (∑ a : Fin m, ∑ b : Fin m, if a.val + 1 = m ∧ b.val = 0 then X a b * δ ^ m / ϖ else 0) =
    ∑ a : Fin m, δ / cc m δ ϖ a.val * X a (sh hm a) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib, Finset.sum_eq_single (sh hm a)]
  · have e1 := sh_val hm a
    unfold cc
    by_cases ha : a.val + 1 = m
    · rw [if_pos ha] at e1
      rw [if_neg (by rw [e1]; omega), if_pos ⟨ha, e1⟩, if_pos ha, zero_add]
      field_simp
    · rw [if_neg ha] at e1
      rw [if_pos ⟨Nat.zero_le _, e1.symm⟩, if_neg (fun h => ha h.1), if_neg ha, add_zero, div_self hδ, one_mul]
  · intro b _ hb
    have hb' : b.val ≠ (sh hm a).val := fun h => hb (Fin.ext h)
    rw [sh_val] at hb'
    have := b.2
    rw [if_neg, if_neg, add_zero]
    · rintro ⟨h1, h2⟩; rw [if_pos h1] at hb'; exact hb' h2
    · rintro ⟨-, h2⟩; rw [if_neg (by omega)] at hb'; exact hb' h2.symm
  · intro h; exact absurd (mem_univ _) h

theorem T_conj (hm : 0 < m) {δ ϖ : K} (hδ : δ ≠ 0) (hϖ : ϖ ≠ 0) (x y : Matrix (Fin m) (Fin m) K)
    (hy : ∀ a b, y a b = cc m δ ϖ a.val * x (sh hm a) (sh hm b) / cc m δ ϖ b.val) :
    ∑ a : Fin m, δ / cc m δ ϖ a.val * y a (sh hm a) = ∑ a : Fin m, δ / cc m δ ϖ a.val * x a (sh hm a) := by
  rw [← (sh_bij hm).sum_comp fun a => δ / cc m δ ϖ a.val * x a (sh hm a)]
  refine sum_congr rfl fun a _ => ?_
  rw [hy]
  have h1 := cc_ne (m := m) hδ hϖ a.val
  have h2 := cc_ne (m := m) hδ hϖ (sh hm a).val
  field_simp

end GeneralLinearForms.Proofs₂.SimpleSupercuspidalElement
