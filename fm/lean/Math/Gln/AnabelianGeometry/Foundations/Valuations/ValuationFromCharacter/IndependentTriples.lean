import Mathlib

namespace PadicSections.G.P3L

open Polynomial

variable {A : Type} [Field A] (k : Subfield A)

def LinearIndependentTriple (a b c : A) : Prop :=
  ∀ α β γ : k, (α : A) * a + β * b + γ * c = 0 → α = 0 ∧ β = 0 ∧ γ = 0

theorem linearIndependent_triple_of_ind3 {a b c : A} (h : LinearIndependentTriple k a b c) : LinearIndependent k ![a, b, c] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_three] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hg
  have := h (g 0) (g 1) (g 2) (by simp only [Algebra.smul_def] at hg; exact hg)
  fin_cases i
  · exact this.1
  · exact this.2.1
  · exact this.2.2

theorem linearIndependentTriple_of_notMem {w v : A} (hw : w ∉ k) (hv : ¬ ∃ α β : k, v = α + β * w) : LinearIndependentTriple k 1 w v := by
  intro α β γ h
  by_cases hγ : γ = 0
  · subst hγ
    by_cases hβ : β = 0
    · subst hβ
      simp at h
      exact ⟨h, rfl, rfl⟩
    · exfalso
      apply hw
      simp only [ZeroMemClass.coe_zero, zero_mul, add_zero, mul_one] at h
      have hβ' : (β : A) ≠ 0 := by exact_mod_cast hβ
      have : w = ((-α / β : k) : A) := by
        push_cast
        field_simp
        linear_combination h
      rw [this]; exact SetLike.coe_mem _
  · exfalso
    apply hv
    have hγ' : (γ : A) ≠ 0 := by exact_mod_cast hγ
    refine ⟨-α / γ, -β / γ, ?_⟩
    push_cast
    field_simp
    linear_combination h

theorem linearIndependentTriple_swap {a b : A} (h : LinearIndependentTriple k 1 a b) : LinearIndependentTriple k 1 b a := by
  intro α β γ e
  obtain ⟨h1, h2, h3⟩ := h α γ β (by linear_combination e)
  exact ⟨h1, h3, h2⟩

theorem linearIndependentTriple_add_left {a b : A} (h : LinearIndependentTriple k 1 a b) : LinearIndependentTriple k 1 (a + b) b := by
  intro α β γ e
  obtain ⟨h1, h2, h3⟩ := h α β (β + γ) (by push_cast; linear_combination e)
  refine ⟨h1, h2, ?_⟩
  rw [h2, zero_add] at h3; exact h3

theorem linearIndependentTriple_neg {a b : A} (h : LinearIndependentTriple k 1 a b) : LinearIndependentTriple k 1 a (-b) := by
  intro α β γ e
  obtain ⟨h1, h2, h3⟩ := h α β (-γ) (by push_cast; linear_combination e)
  exact ⟨h1, h2, neg_eq_zero.mp h3⟩

theorem notMem_right_of_linearIndependentTriple {a b : A} (h : LinearIndependentTriple k 1 a b) : b ∉ k := by
  intro hb
  have := h (-⟨b, hb⟩) 0 1 (by push_cast; ring)
  exact one_ne_zero this.2.2

theorem notMem_left_of_linearIndependentTriple {a b : A} (h : LinearIndependentTriple k 1 a b) : a ∉ k := notMem_right_of_linearIndependentTriple k (linearIndependentTriple_swap k h)

end PadicSections.G.P3L
