import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.HomRank.LinearIndependence

noncomputable section

open Classical

namespace PadicSections.G.Injectivity₂

open Matrix PadicSections.G.HomMatrixIndependence

variable {l : ℕ} [Fact l.Prime] {A : Type} [AddCommGroup A] {n n' : Type} [Fintype n] [Fintype n']

set_option linter.unusedSectionVars false

theorem cl2 {p : ℕ} (hp : p.Prime) {Hm H : Set A} (hHHm : H ⊆ Hm)
    (hpe : ∀ u ∈ Hm, ∃ e : ℕ, p ^ e • u ∈ H) (Q : A → ℚ) (hQ0 : ∀ u ∈ Hm, 0 ≤ Q u)
    (hQ1 : ∀ u ∈ Hm, Q u = 0 → u = 0) (hQ3 : ∀ u ∈ H, ∃ m : ℤ, Q u = m)
    (hQ4 : ∀ u ∈ Hm, ∀ m : ℕ, m • u ∈ Hm → Q (m • u) = (m : ℚ) ^ 2 * Q u)
    (mat : A → Matrix n' n ℚ_[l]) (hmadd : ∀ u w, mat (u + w) = mat u + mat w)
    (hdiv : ∀ v ∈ H, mat v = 0 → ∃ v' ∈ H, v = l • v') :
    ∀ u ∈ Hm, mat u = 0 → u = 0 := by
  intro u hu hmu
  obtain ⟨e0, he0⟩ := hpe u hu
  set w := p ^ e0 • u with hw
  have hmw : mat w = 0 := by rw [hw, mat_nsmul mat hmadd, hmu, smul_zero]
  have hl0 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have hj : ∀ j : ℕ, ∃ v ∈ H, mat v = 0 ∧ w = l ^ j • v := by
    intro j
    induction j with
    | zero => exact ⟨w, he0, hmw, by rw [pow_zero, one_smul]⟩
    | succ j ih =>
      obtain ⟨v, hvH, hmv, hwv⟩ := ih
      obtain ⟨v', hv'H, hvv'⟩ := hdiv v hvH hmv
      refine ⟨v', hv'H, ?_, ?_⟩
      · have := hmv
        rw [hvv', mat_nsmul mat hmadd] at this
        exact (smul_eq_zero.1 this).resolve_left hl0
      · rw [hwv, hvv', smul_smul, ← pow_succ]
  by_contra hne
  have hQu : Q u ≠ 0 := fun h => hne (hQ1 u hu h)
  have hQw : Q w = ((p ^ e0 : ℕ) : ℚ) ^ 2 * Q u := hQ4 u hu _ (hHHm he0)
  have hQwpos : 0 < Q w := by
    rw [hQw]
    have hp0 : (0 : ℚ) < ((p ^ e0 : ℕ) : ℚ) ^ 2 := by
      have : (0 : ℚ) < ((p ^ e0 : ℕ) : ℚ) := by exact_mod_cast pow_pos hp.pos _
      positivity
    exact mul_pos hp0 (lt_of_le_of_ne (hQ0 u hu) (Ne.symm hQu))
  set j := ⌈Q w⌉₊
  obtain ⟨v, hvH, -, hwv⟩ := hj j
  have hQv : Q w = ((l ^ j : ℕ) : ℚ) ^ 2 * Q v := by
    rw [hwv]; exact hQ4 v (hHHm hvH) _ (by rw [← hwv]; exact hHHm he0)
  obtain ⟨m, hm⟩ := hQ3 v hvH
  have hm0 : (0 : ℚ) ≤ m := by rw [← hm]; exact hQ0 v (hHHm hvH)
  have hm1 : (1 : ℚ) ≤ m := by
    have : m ≠ 0 := by
      intro h; rw [hm, h] at hQv; simp at hQv; linarith
    have : (1 : ℤ) ≤ m := by
      have : (0 : ℤ) ≤ m := by exact_mod_cast hm0
      omega
    exact_mod_cast this
  have hlt : (j : ℚ) < ((l ^ j : ℕ) : ℚ) := by exact_mod_cast Nat.lt_pow_self (Fact.out : l.Prime).one_lt
  have hle1 : ((l ^ j : ℕ) : ℚ) ≤ ((l ^ j : ℕ) : ℚ) ^ 2 := by
    have : (1 : ℚ) ≤ ((l ^ j : ℕ) : ℚ) := by exact_mod_cast Nat.one_le_pow _ _ (Fact.out : l.Prime).pos
    nlinarith
  have hceil : Q w ≤ (j : ℚ) := Nat.le_ceil _
  have : ((l ^ j : ℕ) : ℚ) ^ 2 ≤ Q w := by
    rw [hQv, hm]
    have h2 : (0 : ℚ) ≤ ((l ^ j : ℕ) : ℚ) ^ 2 := by positivity
    nlinarith
  linarith

end PadicSections.G.Injectivity₂
