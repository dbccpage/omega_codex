import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AbelianHurwitz.ComapValuation
import Gln.AnabelianGeometry.Foundations.Curves.AbelianHurwitz.UnramifiedLemmas

noncomputable section

namespace PadicSections
namespace G

theorem exists_valuation_eq_uniformizer_pow_of_between {L : Type*} [Field L] (A : ValuationSubring L) (t : L)
    (hunif : ∀ a, A.valuation a < 1 → A.valuation a ≤ A.valuation t) :
    ∀ N : ℕ, ∀ b : L, A.valuation t ^ N < A.valuation b → A.valuation b < 1 →
      ∃ i, 1 ≤ i ∧ i < N ∧ A.valuation b = A.valuation t ^ i := by
  intro N
  induction N with
  | zero =>
    intro b h1 h2
    rw [pow_zero] at h1
    exact absurd (h1.trans h2) (lt_irrefl _)
  | succ N ih =>
    intro b h1 h2
    have hb := hunif b h2
    rcases eq_or_lt_of_le hb with e | lt
    · rcases Nat.eq_zero_or_pos N with hN | hN
      · subst hN
        rw [zero_add, pow_one, e] at h1
        exact absurd h1 (lt_irrefl _)
      · exact ⟨1, le_rfl, by omega, by rw [pow_one, e]⟩
    · have hvt : 0 < A.valuation t := lt_of_le_of_lt zero_le' lt
      have h2' : A.valuation (b * t⁻¹) < 1 := by
        rw [map_mul, map_inv₀, mul_inv_lt_iff₀ hvt, one_mul]
        exact lt
      have h1' : A.valuation t ^ N < A.valuation (b * t⁻¹) := by
        rw [map_mul, map_inv₀, lt_mul_inv_iff₀ hvt, ← pow_succ]
        exact h1
      obtain ⟨i, hi1, hiN, hi⟩ := ih (b * t⁻¹) h1' h2'
      refine ⟨i + 1, by omega, by omega, ?_⟩
      rw [map_mul, map_inv₀] at hi
      rw [pow_succ, ← hi, mul_assoc, inv_mul_cancel₀ hvt.ne', mul_one]

theorem exists_uniformizer_comap_of_isAlgebraic {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (A : ValuationSubring L) (hA : A ≠ ⊤) (t : L)
    (ht1 : A.valuation t < 1)
    (hunif : ∀ a, A.valuation a < 1 → A.valuation a ≤ A.valuation t) :
    A.comap (algebraMap K L) ≠ ⊤ ∧ ∃ s : K, (A.comap (algebraMap K L)).valuation s < 1 ∧
      ∀ a : K, (A.comap (algebraMap K L)).valuation a < 1 →
        (A.comap (algebraMap K L)).valuation a ≤ (A.comap (algebraMap K L)).valuation s := by
  classical
  set f := algebraMap K L with hf
  set B := A.comap f with hB
  have hvt : A.valuation t ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ : ∃ x, x ∉ A := by
      by_contra hc
      push_neg at hc
      exact hA (eq_top_iff.2 fun x _ => hc x)
    have hx0 : x ≠ 0 := by rintro rfl; exact hx A.zero_mem
    have hxi : A.valuation x⁻¹ < 1 := by
      rw [map_inv₀]
      have : 1 < A.valuation x := by
        rw [← not_le, A.valuation_le_one_iff]; exact hx
      exact inv_lt_one_of_one_lt₀ this
    have := hunif x⁻¹ hxi
    rw [h0, le_zero_iff] at this
    simp [hx0] at this
  have ht0 : t ≠ 0 := by rintro rfl; exact hvt (map_zero _)
  obtain ⟨a, -, e, he1, hae⟩ := exists_valuation_algebraMap_eq_pow (K := K) A t ht0
    (Algebra.IsIntegral.isIntegral t)
  have hex : ∃ j, 1 ≤ j ∧ ∃ a : K, A.valuation (f a) = A.valuation t ^ j := ⟨e, he1, a, hae⟩
  obtain ⟨hj1, s, hs⟩ := Nat.find_spec hex
  have hs1 : A.valuation (f s) < 1 := by
    rw [hs]; exact pow_lt_one₀ zero_le' ht1 (by omega)
  have key : ∀ x : K, B.valuation x < 1 → B.valuation x ≤ B.valuation s := by
    intro x hx
    rw [valuation_le_iff_of_comap_eq₂ f A B hB.symm]
    rw [valuation_lt_one_iff_of_comap_eq f A B hB.symm] at hx
    by_contra hlt
    rw [not_le, hs] at hlt
    obtain ⟨i, hi1, hij, hi⟩ := exists_valuation_eq_uniformizer_pow_of_between A t hunif _ (f x) hlt hx
    exact Nat.find_min hex hij ⟨hi1, x, hi⟩
  refine ⟨?_, s, (valuation_lt_one_iff_of_comap_eq f A B hB.symm s).2 hs1, key⟩
  intro htop
  have hsi : s⁻¹ ∈ B := by rw [htop]; exact ValuationSubring.mem_top _
  rw [hB, ValuationSubring.mem_comap, ← A.valuation_le_one_iff, map_inv₀, map_inv₀] at hsi
  have hpos : 0 < A.valuation (f s) := by
    rw [hs]; exact pow_pos (zero_lt_iff.2 hvt) _
  rw [inv_le_one₀ hpos] at hsi
  exact absurd (hsi.trans_lt hs1) (lt_irrefl _)

end G
end PadicSections
