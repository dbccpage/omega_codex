import Gln.AnabelianGeometry.Foundations.MagnusRankThree.NormalForm.Existence
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.WordCoefficients


namespace PadicSections
namespace MagnusRankThree

open MagnusFiltration

def IsLongNormalImage {g : ℕ} (hg : 1 ≤ g) {R : Type} [Ring R] (φ : FreeAlgebra ℤ (SL g) →+* R)
    (d : ℕ) (q : R) : Prop :=
  ∃ s : IntWordComb (SL g), (∀ l ∈ s.support, SNormal hg l) ∧ (∀ l ∈ s.support, d ≤ l.length) ∧
    φ (wordCombToFreeAlgebra s) = q

section
variable {g : ℕ} (hg : 1 ≤ g) {R : Type} [Ring R] (φ : FreeAlgebra ℤ (SL g) →+* R)

theorem isLongNormalImage_zero (d : ℕ) : IsLongNormalImage hg φ d 0 :=
  ⟨0, by simp, by simp, by simp [wordCombToFreeAlgebra]⟩

theorem isLongNormalImage_mono {d d' : ℕ} (h : d ≤ d') {q : R} (hq : IsLongNormalImage hg φ d' q) :
    IsLongNormalImage hg φ d q := by
  obtain ⟨s, h1, h2, h3⟩ := hq
  exact ⟨s, h1, fun l hl => le_trans h (h2 l hl), h3⟩

theorem isLongNormalImage_add {d : ℕ} {q q' : R} (h : IsLongNormalImage hg φ d q)
    (h' : IsLongNormalImage hg φ d q') : IsLongNormalImage hg φ d (q + q') := by
  obtain ⟨s, hs1, hs2, hs3⟩ := h
  obtain ⟨s', hs1', hs2', hs3'⟩ := h'
  refine ⟨s + s', fun l hl => ?_, fun l hl => ?_, ?_⟩
  · rcases Finset.mem_union.mp (Finsupp.support_add hl) with h | h
    · exact hs1 l h
    · exact hs1' l h
  · rcases Finset.mem_union.mp (Finsupp.support_add hl) with h | h
    · exact hs2 l h
    · exact hs2' l h
  · rw [wordCombToFreeAlgebra_add, map_add, hs3, hs3']

theorem isLongNormalImage_smul {d : ℕ} (c : ℤ) {q : R} (h : IsLongNormalImage hg φ d q) :
    IsLongNormalImage hg φ d (c • q) := by
  obtain ⟨s, hs1, hs2, hs3⟩ := h
  refine ⟨c • s, fun l hl => hs1 l (Finsupp.support_smul hl),
    fun l hl => hs2 l (Finsupp.support_smul hl), ?_⟩
  rw [wordCombToFreeAlgebra_smul, map_zsmul, hs3]

theorem isLongNormalImage_sum {d : ℕ} {ι : Type} (t : Finset ι) (q : ι → R)
    (h : ∀ i ∈ t, IsLongNormalImage hg φ d (q i)) : IsLongNormalImage hg φ d (∑ i ∈ t, q i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isLongNormalImage_zero hg φ d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact isLongNormalImage_add hg φ (h a (Finset.mem_insert_self a t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isLongNormalImage_word (e : List (SL g)) (hn : SNormal hg e) :
    IsLongNormalImage hg φ e.length (φ (freeAlgebraWord e)) := by
  refine ⟨Finsupp.single e 1, fun l hl => ?_, fun l hl => ?_, ?_⟩
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hl)]; exact hn
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hl)]
  · rw [wordCombToFreeAlgebra_single, one_smul]

theorem isLongNormalImage_mid (d k : ℕ) (x : FreeAlgebra ℤ (SL g)) (hx : WordCoefficientFiltration.Filt k x)
    (u v : List (SL g)) (hk : d < u.length + k + v.length)
    (ih : ∀ e : List (SL g), d < e.length → IsLongNormalImage hg φ d (φ (freeAlgebraWord e))) :
    IsLongNormalImage hg φ d (φ (freeAlgebraWord u) * φ x * φ (freeAlgebraWord v)) := by
  rw [WordCoefficientFiltration.decomp x, map_sum, Finset.mul_sum, Finset.sum_mul]
  apply isLongNormalImage_sum; intro m hm
  rw [map_zsmul, mul_smul_comm, smul_mul_assoc]
  apply isLongNormalImage_smul
  have h3 : k ≤ m.toList.length := by
    by_contra h'; exact WordCoefficientFiltration.mem_supp hm (hx _ (by omega))
  rw [← map_mul, ← map_mul, ← WordCoefficientFiltration.freeAlgebraWord_append₂, ← WordCoefficientFiltration.freeAlgebraWord_append₂]
  exact ih _ (by simp only [List.length_append]; omega)

end

end MagnusRankThree
end PadicSections

namespace PadicSections
namespace MagnusRankThree

open MagnusFiltration

section
variable {g : ℕ} (hg : 1 ≤ g) {R : Type} [Ring R] (φ : FreeAlgebra ℤ (SL g) →+* R)
  (c : SL g → SL g → ℤ) (hc : ∀ a b : SL g, (a.1 = ⟨0, hg⟩ ∨ b.1 = ⟨0, hg⟩) → c a b = 0)
  (ρ : FreeAlgebra ℤ (SL g)) (hρ : WordCoefficientFiltration.Filt 3 ρ)
  (hφ : φ (FreeAlgebra.ι ℤ (⟨0, hg⟩, true) * FreeAlgebra.ι ℤ (⟨0, hg⟩, false) -
    FreeAlgebra.ι ℤ (⟨0, hg⟩, false) * FreeAlgebra.ι ℤ (⟨0, hg⟩, true) +
    ∑ a : SL g, ∑ b : SL g, c a b • (FreeAlgebra.ι ℤ a * FreeAlgebra.ι ℤ b) + ρ) = 0)
  (L : ℕ) (hL : ∀ e : List (SL g), L ≤ e.length → φ (freeAlgebraWord e) = 0)

include hφ in
theorem map_word_swap_eq_add_sum_add_rem (u v : List (SL g)) :
    φ (freeAlgebraWord (u ++ (⟨0, hg⟩, false) :: (⟨0, hg⟩, true) :: v)) =
      φ (freeAlgebraWord (u ++ (⟨0, hg⟩, true) :: (⟨0, hg⟩, false) :: v)) +
      ∑ a : SL g, ∑ b : SL g, c a b • φ (freeAlgebraWord (u ++ a :: b :: v)) +
      φ (freeAlgebraWord u) * φ ρ * φ (freeAlgebraWord v) := by
  have hrel : φ (FreeAlgebra.ι ℤ (⟨0, hg⟩, false) * FreeAlgebra.ι ℤ (⟨0, hg⟩, true)) =
      φ (FreeAlgebra.ι ℤ (⟨0, hg⟩, true) * FreeAlgebra.ι ℤ (⟨0, hg⟩, false)) +
      ∑ a : SL g, ∑ b : SL g, c a b • φ (FreeAlgebra.ι ℤ a * FreeAlgebra.ι ℤ b) + φ ρ := by
    simp only [map_add, map_sub, map_sum, map_zsmul] at hφ
    calc _ = φ (FreeAlgebra.ι ℤ (⟨0, hg⟩, false) * FreeAlgebra.ι ℤ (⟨0, hg⟩, true)) +
        (φ (FreeAlgebra.ι ℤ (⟨0, hg⟩, true) * FreeAlgebra.ι ℤ (⟨0, hg⟩, false)) -
        φ (FreeAlgebra.ι ℤ (⟨0, hg⟩, false) * FreeAlgebra.ι ℤ (⟨0, hg⟩, true)) +
        ∑ a : SL g, ∑ b : SL g, c a b • φ (FreeAlgebra.ι ℤ a * FreeAlgebra.ι ℤ b) + φ ρ) := by
          rw [hφ, add_zero]
      _ = _ := by abel
  rw [map_freeAlgebraWord_append_pair, map_freeAlgebraWord_append_pair, hrel]
  simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    map_freeAlgebraWord_append_pair]

include hc hρ hφ hL in
theorem isLongNormalImage_of_le_length_add : ∀ (k : ℕ) (e : List (SL g)), L ≤ e.length + k →
    IsLongNormalImage hg φ e.length (φ (freeAlgebraWord e)) := by
  intro k
  induction k with
  | zero => intro e he; rw [hL e (by omega)]; exact isLongNormalImage_zero hg φ _
  | succ k ihk =>
    have inner : ∀ (n : ℕ) (e : List (SL g)), letterInversions hg e < n → ∀ d, e.length = d →
        L ≤ d + (k + 1) → IsLongNormalImage hg φ d (φ (freeAlgebraWord e)) := by
      intro n
      induction n with
      | zero => intro e he; omega
      | succ n ih =>
        intro e he d hd hLd
        by_cases hn : SNormal hg e
        · rw [← hd]; exact isLongNormalImage_word hg φ e hn
        · obtain ⟨u, v, rfl⟩ := exists_append_of_not_normal hg e hn
          rw [map_word_swap_eq_add_sum_add_rem hg φ c ρ hφ]
          apply isLongNormalImage_add
          apply isLongNormalImage_add
          · exact ih _ (by have := letterInversions_swap_lt hg u v; omega) d (by rw [← hd]; simp) hLd
          · apply isLongNormalImage_sum; intro a _
            apply isLongNormalImage_sum; intro b _
            by_cases hab : a.1 = ⟨0, hg⟩ ∨ b.1 = ⟨0, hg⟩
            · rw [hc a b hab, zero_smul]; exact isLongNormalImage_zero hg φ d
            · rw [not_or] at hab
              apply isLongNormalImage_smul
              exact ih _ (by have := letterInversions_pair_lt hg a b hab.1 hab.2 u v; omega) d
                (by rw [← hd]; simp) hLd
          · have hd' : d = u.length + 2 + v.length := by rw [← hd]; simp; omega
            refine isLongNormalImage_mid hg φ d 3 ρ hρ u v (by omega) fun e' he' => ?_
            exact isLongNormalImage_mono hg φ (by omega) (ihk e' (by omega))
    intro e he
    exact inner _ e (Nat.lt_succ_self _) _ rfl he

include hc hρ hφ hL in
theorem isLongNormalImage_freeAlgebraWord (e : List (SL g)) : IsLongNormalImage hg φ e.length (φ (freeAlgebraWord e)) :=
  isLongNormalImage_of_le_length_add hg φ c hc ρ hρ hφ L hL L e (by omega)

end

end MagnusRankThree
end PadicSections
