import Gln.AnabelianGeometry.Foundations.MagnusRankThree.NormalForm.HomogeneousCombinations

namespace PadicSections
namespace MagnusRankThree

open MagnusFiltration

section
variable {g : ℕ} (hg : 1 ≤ g) {R : Type} [Ring R] (φ : FreeAlgebra ℤ (SL g) →+* R)
  (c : SL g → SL g → ℤ) (hc : ∀ a b : SL g, (a.1 = ⟨0, hg⟩ ∨ b.1 = ⟨0, hg⟩) → c a b = 0)
  (hφ : φ (FreeAlgebra.ι ℤ (⟨0, hg⟩, true) * FreeAlgebra.ι ℤ (⟨0, hg⟩, false) -
    FreeAlgebra.ι ℤ (⟨0, hg⟩, false) * FreeAlgebra.ι ℤ (⟨0, hg⟩, true) +
    ∑ a : SL g, ∑ b : SL g, c a b • (FreeAlgebra.ι ℤ a * FreeAlgebra.ι ℤ b)) = 0)
include hφ

theorem map_iota_mul_iota_eq_swap_add_sum :
    φ (FreeAlgebra.ι ℤ (⟨0, hg⟩, false) * FreeAlgebra.ι ℤ (⟨0, hg⟩, true)) =
      φ (FreeAlgebra.ι ℤ (⟨0, hg⟩, true) * FreeAlgebra.ι ℤ (⟨0, hg⟩, false)) +
      ∑ a : SL g, ∑ b : SL g, c a b • φ (FreeAlgebra.ι ℤ a * FreeAlgebra.ι ℤ b) := by
  simp only [map_add, map_sub, map_sum, map_zsmul] at hφ
  calc _ = φ (FreeAlgebra.ι ℤ (⟨0, hg⟩, false) * FreeAlgebra.ι ℤ (⟨0, hg⟩, true)) +
      (φ (FreeAlgebra.ι ℤ (⟨0, hg⟩, true) * FreeAlgebra.ι ℤ (⟨0, hg⟩, false)) -
      φ (FreeAlgebra.ι ℤ (⟨0, hg⟩, false) * FreeAlgebra.ι ℤ (⟨0, hg⟩, true)) +
      ∑ a : SL g, ∑ b : SL g, c a b • φ (FreeAlgebra.ι ℤ a * FreeAlgebra.ι ℤ b)) := by
        rw [hφ, add_zero]
    _ = _ := by abel

theorem map_word_swap_eq_add_sum (u v : List (SL g)) :
    φ (freeAlgebraWord (u ++ (⟨0, hg⟩, false) :: (⟨0, hg⟩, true) :: v)) =
      φ (freeAlgebraWord (u ++ (⟨0, hg⟩, true) :: (⟨0, hg⟩, false) :: v)) +
      ∑ a : SL g, ∑ b : SL g, c a b • φ (freeAlgebraWord (u ++ a :: b :: v)) := by
  rw [map_freeAlgebraWord_append_pair, map_freeAlgebraWord_append_pair, map_iota_mul_iota_eq_swap_add_sum hg φ c hφ]
  simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    map_freeAlgebraWord_append_pair]

include hc

theorem isHomogeneousNormalImage_of_letterInversions_lt : ∀ (n : ℕ) (e : List (SL g)), letterInversions hg e < n → ∀ d, e.length = d →
    IsHomogeneousNormalImage hg φ d (φ (freeAlgebraWord e)) := by
  intro n
  induction n with
  | zero => intro e he; omega
  | succ n ih =>
    intro e he d hd
    by_cases hn : SNormal hg e
    · rw [← hd]; exact isHomogeneousNormalImage_word hg φ e hn
    · obtain ⟨u, v, rfl⟩ := exists_append_of_not_normal hg e hn
      rw [map_word_swap_eq_add_sum hg φ c hφ]
      apply isHomogeneousNormalImage_add
      · exact ih _ (by have := letterInversions_swap_lt hg u v; omega) d (by rw [← hd]; simp)
      · apply isHomogeneousNormalImage_sum; intro a _
        apply isHomogeneousNormalImage_sum; intro b _
        by_cases hab : a.1 = ⟨0, hg⟩ ∨ b.1 = ⟨0, hg⟩
        · rw [hc a b hab, zero_smul]; exact isHomogeneousNormalImage_zero hg φ d
        · rw [not_or] at hab
          apply isHomogeneousNormalImage_smul
          exact ih _ (by have := letterInversions_pair_lt hg a b hab.1 hab.2 u v; omega) d
            (by rw [← hd]; simp)

theorem isHomogeneousNormalImage_freeAlgebraWord (e : List (SL g)) : IsHomogeneousNormalImage hg φ e.length (φ (freeAlgebraWord e)) :=
  isHomogeneousNormalImage_of_letterInversions_lt hg φ c hc hφ _ e (Nat.lt_succ_self _) _ rfl

end

end MagnusRankThree
end PadicSections
