import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.CutWords.CutPositions

namespace PadicSections
namespace G
namespace TelescopingCutRefined

open TelescopingCut


theorem exists_ordered_cut_positions (J L n : ℕ) (q ℓ : Fin J → ℕ) (h1 : ∀ j, 1 ≤ ℓ j) (hL : ∀ j, L ≤ q j)
    (hn : ∀ j, q j + ℓ j ≤ n) (hLn : L ≤ n)
    (hdis : ∀ j j', j ≠ j' → ∀ y, q j ≤ y → y < q j + ℓ j → q j' ≤ y → y < q j' + ℓ j' → False) :
    ∃ (σ : Fin J ≃ Fin J) (s t : ℕ → ℕ), s 0 = L ∧ t J = n ∧
      (∀ i : Fin J, t i = q (σ i) ∧ s (i + 1) = q (σ i) + ℓ (σ i)) ∧
      (∀ i, s i ≤ t i) ∧ (∀ i, t i ≤ s (i + 1)) ∧
      (∀ i y, s i ≤ y → y < t i → ∀ j, ¬ (q j ≤ y ∧ y < q j + ℓ j)) ∧
      ∀ (β : Type) (G : ℕ → ℕ → List β), (∀ a b c, a ≤ b → b ≤ c → G a c = G a b ++ G b c) →
        G L n = G (s 0) (t 0) ++
          (List.ofFn fun i : Fin J => G (t i) (s (i + 1)) ++ G (s (i + 1)) (t (i + 1))).flatten := by
  classical
  let σ : Fin J ≃ Fin J := Tuple.sort q
  have hmon : Monotone (q ∘ σ) := Tuple.monotone_sort q
  let t : ℕ → ℕ := fun i => if h : i < J then q (σ ⟨i, h⟩) else n
  let s : ℕ → ℕ := fun i => if i = 0 then L else
    if h : i - 1 < J then q (σ ⟨i - 1, h⟩) + ℓ (σ ⟨i - 1, h⟩) else n
  have hnext : ∀ i (h : i + 1 < J), q (σ ⟨i, by omega⟩) + ℓ (σ ⟨i, by omega⟩) ≤ q (σ ⟨i + 1, h⟩) := by
    intro i h
    have hle : q (σ ⟨i, by omega⟩) ≤ q (σ ⟨i + 1, h⟩) :=
      hmon (show (⟨i, by omega⟩ : Fin J) ≤ ⟨i + 1, h⟩ from Fin.mk_le_mk.2 (by omega))
    by_contra hc
    push Not at hc
    have hne : σ ⟨i, by omega⟩ ≠ σ ⟨i + 1, h⟩ := by
      intro he; have := σ.injective he; simp [Fin.ext_iff] at this
    exact hdis _ _ hne (q (σ ⟨i + 1, h⟩)) hle hc le_rfl (by have := h1 (σ ⟨i + 1, h⟩); omega)
  have hst : ∀ i, s i ≤ t i := by
    intro i
    simp only [s, t]
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      by_cases hJ : 0 < J
      · simp [hJ, hL]
      · simp [hJ, hLn]
    · rw [if_neg (by omega)]
      by_cases hi : i < J
      · rw [dif_pos (by omega), dif_pos hi]
        have := hnext (i - 1) (by omega)
        simp only [show i - 1 + 1 = i by omega] at this
        exact this
      · rw [dif_neg hi]
        by_cases hi1 : i - 1 < J
        · rw [dif_pos hi1]; exact hn _
        · rw [dif_neg hi1]
  have hts : ∀ i, t i ≤ s (i + 1) := by
    intro i
    simp only [s, t, show i + 1 ≠ 0 by omega, if_false, show i + 1 - 1 = i by omega]
    by_cases hi : i < J
    · rw [dif_pos hi, dif_pos hi]; omega
    · rw [dif_neg hi, dif_neg hi]
  have hs_mono : Monotone s := monotone_nat_of_le_succ fun i => le_trans (hst i) (hts i)
  have ht_mono : Monotone t := monotone_nat_of_le_succ fun i => le_trans (hts i) (hst (i + 1))
  refine ⟨σ, s, t, by simp [s], by simp [t], ?_, hst, hts, ?_, ?_⟩
  · intro i
    refine ⟨by simp [t, i.isLt], ?_⟩
    simp [s, i.isLt]
  · intro i y hsy hyt j ⟨hj1, hj2⟩
    obtain ⟨k, rfl⟩ := σ.surjective j
    have htk : t k = q (σ k) := by simp [t, k.isLt]
    have hsk : s (k + 1) = q (σ k) + ℓ (σ k) := by simp [s, k.isLt]
    by_cases hki : (k : ℕ) < i
    · have := hs_mono (show (k : ℕ) + 1 ≤ i by omega); omega
    · have := ht_mono (show i ≤ (k : ℕ) by omega); omega
  · intro β G hG
    have e1 := telescoping_word_concat G hG s t hst hts J
    simp only [show s 0 = L by simp [s], show t J = n by simp [t]] at e1
    rw [e1]
    congr 2
    apply List.ext_getElem <;> simp

end TelescopingCutRefined
end G
end PadicSections
