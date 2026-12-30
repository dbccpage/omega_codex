import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolAction.SymplecticElementWeight
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.NormalForm.Filtration

namespace PadicSections
namespace MagnusRankThree
open PadicSections.MagnusFiltration PadicSections.MagnusFiltration.SurfaceWeightFiltration

def IsCloseToNormalForm (p : ℕ) [Fact p.Prime] (g : ℕ) (hg : 1 ≤ g)
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (w n N r d : ℕ) (x : FreeAlgebra ℤ (SL g)) :
    Prop :=
  ∃ s : IntWordComb (SL g), (∀ l ∈ s.support, SNormal hg l) ∧ M3Homog d s ∧
    SymplecticQuotientMap p r g hg κ (wordCombToFreeAlgebra s) = SymplecticQuotientMap p r g hg κ x ∧
    SurfaceWordRing.mk p g w n (s3back p N g κ (wordCombToFreeAlgebra s)) - SurfaceWordRing.mk p g w n (s3back p N g κ x) ∈
      J p g w n (w * d + r)

section
variable (p : ℕ) [Fact p.Prime] (g : ℕ) (hg : 1 ≤ g)
  (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (w n N r d : ℕ)

theorem isCloseToNormalForm_zero : IsCloseToNormalForm p g hg κ w n N r d 0 :=
  ⟨0, by simp, by simp [M3Homog], by simp [wordCombToFreeAlgebra], by simp [wordCombToFreeAlgebra]⟩

theorem isCloseToNormalForm_add {x y : FreeAlgebra ℤ (SL g)} (hx : IsCloseToNormalForm p g hg κ w n N r d x)
    (hy : IsCloseToNormalForm p g hg κ w n N r d y) : IsCloseToNormalForm p g hg κ w n N r d (x + y) := by
  obtain ⟨s, hs1, hs2, hs3, hs4⟩ := hx
  obtain ⟨s', hs1', hs2', hs3', hs4'⟩ := hy
  refine ⟨s + s', fun l hl => ?_, fun l hl => ?_, ?_, ?_⟩
  · rcases Finset.mem_union.mp (Finsupp.support_add hl) with h | h
    · exact hs1 l h
    · exact hs1' l h
  · rcases Finset.mem_union.mp (Finsupp.support_add hl) with h | h
    · exact hs2 l h
    · exact hs2' l h
  · rw [wordCombToFreeAlgebra_add, map_add, map_add, hs3, hs3']
  · have e : SurfaceWordRing.mk p g w n (s3back p N g κ (wordCombToFreeAlgebra (s + s'))) -
        SurfaceWordRing.mk p g w n (s3back p N g κ (x + y)) =
        (SurfaceWordRing.mk p g w n (s3back p N g κ (wordCombToFreeAlgebra s)) - SurfaceWordRing.mk p g w n (s3back p N g κ x)) +
        (SurfaceWordRing.mk p g w n (s3back p N g κ (wordCombToFreeAlgebra s')) - SurfaceWordRing.mk p g w n (s3back p N g κ y)) := by
      rw [wordCombToFreeAlgebra_add, map_add, map_add, map_add, map_add]; abel
    rw [e]; exact add_mem hs4 hs4'

theorem isCloseToNormalForm_smul (c : ℤ) {x : FreeAlgebra ℤ (SL g)} (hx : IsCloseToNormalForm p g hg κ w n N r d x) :
    IsCloseToNormalForm p g hg κ w n N r d (c • x) := by
  obtain ⟨s, hs1, hs2, hs3, hs4⟩ := hx
  refine ⟨c • s, fun l hl => hs1 l (Finsupp.support_smul hl),
    fun l hl => hs2 l (Finsupp.support_smul hl), ?_, ?_⟩
  · rw [wordCombToFreeAlgebra_smul, map_zsmul, map_zsmul, hs3]
  · rw [wordCombToFreeAlgebra_smul, map_zsmul, map_zsmul, map_zsmul, map_zsmul, ← zsmul_sub]
    exact AddSubgroup.zsmul_mem _ hs4 _

theorem isCloseToNormalForm_sub {x y : FreeAlgebra ℤ (SL g)} (hx : IsCloseToNormalForm p g hg κ w n N r d x)
    (hy : IsCloseToNormalForm p g hg κ w n N r d y) : IsCloseToNormalForm p g hg κ w n N r d (x - y) := by
  have := isCloseToNormalForm_add p g hg κ w n N r d hx (isCloseToNormalForm_smul p g hg κ w n N r d (-1) hy)
  rwa [neg_one_zsmul, ← sub_eq_add_neg] at this

theorem isCloseToNormalForm_sum {ι : Type} (t : Finset ι) (x : ι → FreeAlgebra ℤ (SL g))
    (h : ∀ i ∈ t, IsCloseToNormalForm p g hg κ w n N r d (x i)) :
    IsCloseToNormalForm p g hg κ w n N r d (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isCloseToNormalForm_zero p g hg κ w n N r d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact isCloseToNormalForm_add p g hg κ w n N r d (h a (Finset.mem_insert_self a t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isCloseToNormalForm_word (e : List (SL g)) (he : SNormal hg e) :
    IsCloseToNormalForm p g hg κ w n N r e.length (freeAlgebraWord e) := by
  refine ⟨Finsupp.single e 1, fun l hl => ?_, fun l hl => ?_, ?_, ?_⟩
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hl)]; exact he
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hl)]
  · rw [wordCombToFreeAlgebra_single, one_smul]
  · rw [wordCombToFreeAlgebra_single, one_smul, sub_self]; exact zero_mem _

end

end MagnusRankThree
end PadicSections
