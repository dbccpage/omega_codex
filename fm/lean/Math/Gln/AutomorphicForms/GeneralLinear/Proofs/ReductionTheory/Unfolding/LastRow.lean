import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.Part01

open Matrix

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnfoldingCosetRepresentatives
open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory

theorem lastEntry_eq_of_pos₂ {α : Type} [AddCommMonoid α] {m : ℕ} (hm : 0 < m) (x : Fin m → α) :
    lastEntry x = x ⟨m - 1, by omega⟩ := by
  unfold lastEntry
  rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
  · exact if_pos (by show m - 1 + 1 = m; omega)
  · intro b _ hb
    have : b.val + 1 ≠ m := fun e => hb (Fin.ext (by simp only; omega))
    exact if_neg this
  · intro h; exact absurd (Finset.mem_univ _) h

theorem lastRow_apply₄ {R : Type} [CommRing R] {m : ℕ} (hm : 0 < m) (g : GL (Fin m) R) (b : Fin m) :
    lastRow₄ g b = g.val ⟨m - 1, by omega⟩ b := by
  show lastEntry (fun a => g.val a) b = _
  rw [lastEntry_eq_of_pos₂ hm]

theorem exists_lastRow_eq_of_ne_zero {K : Type} [Field K] {m : ℕ} (ξ : Fin m → K) (hξ : ξ ≠ 0) :
    ∃ γ : GL (Fin m) K, lastRow₄ γ = ξ := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; exact absurd (funext fun i => i.elim0) hξ
    · exact h
  obtain ⟨j, hj⟩ : ∃ j, ξ j ≠ 0 := by
    by_contra hc; push Not at hc; exact hξ (funext hc)
  let L : Fin m := ⟨m - 1, by omega⟩
  let σ := Equiv.swap j L
  let B : Matrix (Fin m) (Fin m) K := updateRow 1 L (ξ ∘ σ)
  have hB : B.det = ξ j := by
    rw [det_of_isLowerTriangular]
    · rw [Finset.prod_eq_single L]
      · simp [B, σ]
      · intro i _ hi; simp [B, updateRow_ne hi]
      · simp
    · intro a b hab
      have hab' : a < b := hab
      have ha : a ≠ L := by
        intro e; subst e
        have := b.isLt; have : (L : ℕ) < b := hab'; simp only [L] at this; omega
      simp only [B, updateRow_ne ha, one_apply_ne (ne_of_lt hab')]
  have hdet : (B.submatrix id σ).det ≠ 0 := by
    rw [det_permute', hB]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, hj]
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ hdet, funext fun b => ?_⟩
  rw [lastRow_apply₄ hm]
  show (B.submatrix id σ) L b = ξ b
  simp [B, σ]
