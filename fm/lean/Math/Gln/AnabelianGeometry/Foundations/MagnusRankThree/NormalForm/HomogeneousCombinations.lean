import Gln.AnabelianGeometry.Foundations.MagnusRankThree.NormalForm.Inversions

namespace PadicSections
namespace MagnusRankThree

open MagnusFiltration

def IsHomogeneousNormalImage {g : ℕ} (hg : 1 ≤ g) {R : Type} [Ring R] (φ : FreeAlgebra ℤ (SL g) →+* R)
    (d : ℕ) (q : R) : Prop :=
  ∃ s : IntWordComb (SL g), (∀ l ∈ s.support, SNormal hg l) ∧ M3Homog d s ∧ φ (wordCombToFreeAlgebra s) = q

section
variable {g : ℕ} (hg : 1 ≤ g) {R : Type} [Ring R] (φ : FreeAlgebra ℤ (SL g) →+* R) (d : ℕ)

theorem isHomogeneousNormalImage_zero : IsHomogeneousNormalImage hg φ d 0 :=
  ⟨0, by simp, by simp [M3Homog], by simp [wordCombToFreeAlgebra]⟩

theorem isHomogeneousNormalImage_add {q q' : R} (h : IsHomogeneousNormalImage hg φ d q) (h' : IsHomogeneousNormalImage hg φ d q') :
    IsHomogeneousNormalImage hg φ d (q + q') := by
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

theorem isHomogeneousNormalImage_smul (c : ℤ) {q : R} (h : IsHomogeneousNormalImage hg φ d q) :
    IsHomogeneousNormalImage hg φ d (c • q) := by
  obtain ⟨s, hs1, hs2, hs3⟩ := h
  refine ⟨c • s, fun l hl => hs1 l (Finsupp.support_smul hl),
    fun l hl => hs2 l (Finsupp.support_smul hl), ?_⟩
  rw [wordCombToFreeAlgebra_smul, map_zsmul, hs3]

theorem isHomogeneousNormalImage_sum {ι : Type} (t : Finset ι) (q : ι → R)
    (h : ∀ i ∈ t, IsHomogeneousNormalImage hg φ d (q i)) : IsHomogeneousNormalImage hg φ d (∑ i ∈ t, q i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isHomogeneousNormalImage_zero hg φ d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact isHomogeneousNormalImage_add hg φ d (h a (Finset.mem_insert_self a t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isHomogeneousNormalImage_word (e : List (SL g)) (hn : SNormal hg e) :
    IsHomogeneousNormalImage hg φ e.length (φ (freeAlgebraWord e)) := by
  refine ⟨Finsupp.single e 1, fun l hl => ?_, fun l hl => ?_, ?_⟩
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hl)]; exact hn
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hl)]
  · rw [wordCombToFreeAlgebra_single, one_smul]

theorem map_freeAlgebraWord_append_pair (a b : SL g) (u v : List (SL g)) :
    φ (freeAlgebraWord (u ++ a :: b :: v)) =
      φ (freeAlgebraWord u) * φ (FreeAlgebra.ι ℤ a * FreeAlgebra.ι ℤ b) * φ (freeAlgebraWord v) := by
  rw [freeAlgebraWord_append, freeAlgebraWord_cons, freeAlgebraWord_cons]
  simp only [map_mul, mul_assoc]

end

end MagnusRankThree
end PadicSections
