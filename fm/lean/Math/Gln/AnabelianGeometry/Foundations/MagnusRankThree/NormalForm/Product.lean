import Gln.AnabelianGeometry.Foundations.MagnusRankThree.NormalForm.Filtration

namespace PadicSections
namespace MagnusRankThree

open MagnusFiltration

section
variable (p N g : ℕ) [Fact p.Prime] (hg : 1 ≤ g) (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p]))

theorem normalProduct_eq_wordNormalFormHom_concat (f f' : IntWordComb (SL g)) : s3mulN p N g hg κ f f' =
      wordNormalFormHom p N g hg κ (Finsupp.sum f fun l c => Finsupp.sum f' fun l' c' =>
        Finsupp.single (l ++ l') (c * c')) := by
  simp only [s3mulN, Finsupp.liftAddHom_apply, Finsupp.sum, AddMonoidHom.finsetSum_apply,
    zmultiplesHom_apply, AddMonoidHom.smul_apply, AddMonoidHom.comp_apply, map_sum, map_zsmul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
  rw [wordNormalFormHom_single, wordNormalFormHom_single, one_smul, smul_smul]

variable (hU : ∀ s : IntWordComb (SL g), (∀ l ∈ s.support, SNormal hg l) →
  SymplecticQuotientMap p N g hg κ (wordCombToFreeAlgebra s) = 0 → s = 0)
include hU

theorem normalProduct_single_rankThreeLetter (hg3 : 3 ≤ g) (k : Fin 3) (a : SL g) :
    s3mulN p N g hg κ (Finsupp.single [rankThreeLetter g hg3 k] 1) (Finsupp.single [a] 1) =
      Finsupp.single [rankThreeLetter g hg3 k, a] 1 ∧
    s3mulN p N g hg κ (Finsupp.single [a] 1) (Finsupp.single [rankThreeLetter g hg3 k] 1) =
      Finsupp.single [a, rankThreeLetter g hg3 k] 1 := by
  have h1 : rankThreeLetter g hg3 k ≠ (⟨0, hg⟩, false) := by fin_cases k <;> simp [rankThreeLetter]
  have h2 : rankThreeLetter g hg3 k ≠ (⟨0, hg⟩, true) := by fin_cases k <;> simp [rankThreeLetter]
  rw [normalProduct_eq_wordNormalFormHom_concat, normalProduct_eq_wordNormalFormHom_concat]
  simp only [Finsupp.sum_single_index, mul_zero, Finsupp.single_zero, mul_one,
    List.singleton_append, wordNormalFormHom_single, one_smul]
  rw [normalForm_eq_single_of_normal p N g hg κ hU _ (by simp [SNormal, h1]),
    normalForm_eq_single_of_normal p N g hg κ hU _ (by simp [SNormal, h2])]
  exact ⟨rfl, rfl⟩

theorem normal_mul_mem_filtration (w m m' : ℕ) (f : IntWordComb (SL g)) (hf : f ∈ WordWeightFiltration p (fun _ : SL g => w) m)
    (f' : IntWordComb (SL g)) (hf' : f' ∈ WordWeightFiltration p (fun _ : SL g => w) m') :
    s3mulN p N g hg κ f f' ∈ WordWeightFiltration p (fun _ : SL g => w) (m + m') := by
  rw [normalProduct_eq_wordNormalFormHom_concat]
  apply wordNormalFormHom_mem_wordWeightFiltration p N g hg κ hU
  rw [mem_wordWeightFiltration_iff] at hf hf'
  simp only [Finsupp.sum]
  refine AddSubgroup.sum_mem _ fun e _ => AddSubgroup.sum_mem _ fun e' _ => ?_
  rw [mem_wordWeightFiltration_iff]; intro l
  rw [Finsupp.single_apply]
  split_ifs with h
  · subst h
    have ha := hf e
    have hb := hf' e'
    rw [listWeight_const] at ha hb ⊢
    have key : ∀ A B : ℕ, m + m' - (A + B) ≤ (m - A) + (m' - B) := by intro A B; omega
    rw [List.length_append, add_mul]
    exact (pow_dvd_pow _ (key _ _)).trans (by rw [pow_add]; exact mul_dvd_mul ha hb)
  · exact dvd_zero _

end

end MagnusRankThree
end PadicSections
