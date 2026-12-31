import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.SchwartzAndHaar

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaRatioChainBound
open GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem chain (n : ℕ) (τ : Fin n → ℝ) (ρ : ℝ) (hρ : 1 ≤ ρ) (h : ∀ i j : Fin n, i.val + 1 = j.val → τ i ≤ ρ * τ j) :
    ∀ (d : ℕ) (i j : Fin n), i.val + d = j.val → τ i ≤ ρ ^ d * τ j := by
  intro d
  induction d with
  | zero => intro i j e; have : i = j := Fin.ext (by omega); rw [this]; simp
  | succ d ih =>
    intro i j e
    have hk : i.val + 1 < n := by have := j.isLt; omega
    have h1 := h i ⟨i.val + 1, hk⟩ rfl
    have h2 := ih ⟨i.val + 1, hk⟩ j (by simp only; omega)
    calc τ i ≤ ρ * τ ⟨i.val + 1, hk⟩ := h1
      _ ≤ ρ * (ρ ^ d * τ j) := by gcongr
      _ = ρ ^ (d + 1) * τ j := by ring

theorem main : St_cc := by
  intro n τ ρ q hτ hρ h hq j
  have ch := chain n τ ρ hρ h
  have p0 : 0 < ρ := by linarith
  have key : ∀ l : Fin n, (if j ≤ l then τ l else 1) ≤ ρ ^ n * (if q < l then τ l else 1) := by
    intro l
    have hl := l.isLt
    have one : (1 : ℝ) ≤ ρ ^ n := one_le_pow₀ hρ
    by_cases h1 : j ≤ l <;> by_cases h2 : q < l
    · rw [if_pos h1, if_pos h2]; nlinarith [hτ l]
    · rw [if_pos h1, if_neg h2]
      have hle : l.val ≤ q.val := not_lt.1 h2
      have := ch (q.val - l.val) l q (by omega)
      rw [hq, mul_one] at this
      rw [mul_one]
      exact this.trans (pow_le_pow_right₀ hρ (by have := q.isLt; omega))
    · rw [if_neg h1, if_pos h2]
      have hlt : q.val < l.val := h2
      have := ch (l.val - q.val) q l (by omega)
      rw [hq] at this
      exact this.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hρ (by omega)) (hτ l).le)
    · rw [if_neg h1, if_neg h2, mul_one]; exact one
  rw [Finset.prod_filter, Finset.prod_filter]
  calc ∏ l, (if j ≤ l then τ l else 1) ≤ ∏ l : Fin n, ρ ^ n * (if q < l then τ l else 1) :=
        Finset.prod_le_prod₀ (fun l _ => by split_ifs; exacts [(hτ l).le, zero_le_one]) fun l _ => key l
    _ = ρ ^ (n * n) * ∏ l, (if q < l then τ l else 1) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

end GeneralLinearForms.Proofs₂.IwasawaRatioChainBound
