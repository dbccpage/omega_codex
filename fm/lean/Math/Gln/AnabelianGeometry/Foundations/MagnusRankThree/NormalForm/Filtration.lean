import Gln.AnabelianGeometry.Foundations.MagnusRankThree.NormalForm.QuotientMap

namespace PadicSections
namespace MagnusRankThree

open MagnusFiltration

theorem listWeight_const {X : Type} (w : ℕ) (l : List X) : listWeight (fun _ : X => w) l = l.length * w := by
  induction l with
  | nil => simp [listWeight]
  | cons a l ih =>
    simp only [listWeight, List.map_cons, List.sum_cons, List.length_cons] at *
    rw [ih]; ring

theorem mem_wordWeightFiltration_iff {X : Type} (p : ℕ) (wt : X → ℕ) (n : ℕ) (f : IntWordComb X) :
    f ∈ WordWeightFiltration p wt n ↔ ∀ l, (p : ℤ) ^ (n - listWeight wt l) ∣ f l := Iff.rfl

section
variable (p N g : ℕ) [Fact p.Prime] (hg : 1 ≤ g) (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p]))

theorem wordNormalFormHom_single (e : List (SL g)) (c : ℤ) :
    wordNormalFormHom p N g hg κ (Finsupp.single e c) = c • rankThreeNormalForm p N g hg κ e := by
  simp [wordNormalFormHom]

theorem wordNormalFormHom_apply (f : IntWordComb (SL g)) (l : List (SL g)) :
    wordNormalFormHom p N g hg κ f l = ∑ e ∈ f.support, f e * rankThreeNormalForm p N g hg κ e l := by
  simp only [wordNormalFormHom, Finsupp.liftAddHom_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    zmultiplesHom_apply, Finsupp.smul_apply, smul_eq_mul]

variable (hU : ∀ s : IntWordComb (SL g), (∀ l ∈ s.support, SNormal hg l) →
  SymplecticQuotientMap p N g hg κ (wordCombToFreeAlgebra s) = 0 → s = 0)
include hU

theorem wordNormalFormHom_spec (f : IntWordComb (SL g)) :
    (∀ l ∈ (wordNormalFormHom p N g hg κ f).support, SNormal hg l) ∧
    SymplecticQuotientMap p N g hg κ (wordCombToFreeAlgebra (wordNormalFormHom p N g hg κ f)) = SymplecticQuotientMap p N g hg κ (wordCombToFreeAlgebra f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp [wordCombToFreeAlgebra]
  | add f f' hf hf' =>
    rw [map_add]
    refine ⟨fun l hl => ?_, ?_⟩
    · rcases Finset.mem_union.mp (Finsupp.support_add hl) with h | h
      · exact hf.1 l h
      · exact hf'.1 l h
    · rw [wordCombToFreeAlgebra_add, wordCombToFreeAlgebra_add, map_add, map_add, hf.2, hf'.2]
  | single e c =>
    rw [wordNormalFormHom_single]
    obtain ⟨h1, h2, -⟩ := normalForm_spec_symplecticQuotientMap p N g hg κ hU e
    refine ⟨fun l hl => h1 l (Finsupp.support_smul hl), ?_⟩
    rw [wordCombToFreeAlgebra_smul, map_zsmul, h2, wordCombToFreeAlgebra_single, map_zsmul]

theorem exists_length_eq_of_wordNormalFormHom_ne_zero (f : IntWordComb (SL g)) (l : List (SL g)) (hl : wordNormalFormHom p N g hg κ f l ≠ 0) :
    ∃ e ∈ f.support, e.length = l.length := by
  rw [wordNormalFormHom_apply] at hl
  obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
  refine ⟨e, he, ?_⟩
  have hl' : l ∈ (rankThreeNormalForm p N g hg κ e).support :=
    Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hne)
  exact ((normalForm_spec_symplecticQuotientMap p N g hg κ hU e).2.2 l hl').symm

theorem homogeneous_wordNormalFormHom (d : ℕ) (f : IntWordComb (SL g)) (hf : M3Homog d f) :
    M3Homog d (wordNormalFormHom p N g hg κ f) := by
  intro l hl
  obtain ⟨e, he, hlen⟩ := exists_length_eq_of_wordNormalFormHom_ne_zero p N g hg κ hU f l (Finsupp.mem_support_iff.mp hl)
  rw [← hlen]; exact hf e he

theorem wordNormalFormHom_mem_wordWeightFiltration (w n : ℕ) (f : IntWordComb (SL g)) (hf : f ∈ WordWeightFiltration p (fun _ : SL g => w) n) :
    wordNormalFormHom p N g hg κ f ∈ WordWeightFiltration p (fun _ : SL g => w) n := by
  rw [mem_wordWeightFiltration_iff] at hf ⊢
  intro l
  rw [wordNormalFormHom_apply]
  refine Finset.dvd_sum fun e _ => ?_
  by_cases h : rankThreeNormalForm p N g hg κ e l = 0
  · rw [h, mul_zero]; exact dvd_zero _
  · have hlen := (normalForm_spec_symplecticQuotientMap p N g hg κ hU e).2.2 l (Finsupp.mem_support_iff.mpr h)
    have := hf e
    rw [listWeight_const] at this
    rw [listWeight_const, hlen]
    exact Dvd.dvd.mul_right this _

end

end MagnusRankThree
end PadicSections
