import Gln.AnabelianGeometry.Foundations.MagnusRankThree.NormalForm.Product
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.NormalForm.Derivation
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.NormalForm.Independence

namespace PadicSections
namespace MagnusRankThree

open MagnusFiltration

theorem normalFormDerivation_single_letter (p N g : ℕ) [Fact p.Prime] (hg : 1 ≤ g)
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p]))
    (hU : ∀ s : IntWordComb (SL g), (∀ l ∈ s.support, SNormal hg l) →
      SymplecticQuotientMap p N g hg κ (wordCombToFreeAlgebra s) = 0 → s = 0)
    (M : Matrix (SL g) (SL g) ℤ) (a : SL g) :
    normalFormDerivation p N g hg κ M (Finsupp.single [a] 1) = ∑ b, Finsupp.single [b] (M b a) := by
  rw [normalFormDerivation, AddMonoidHom.comp_apply, leibniz_single_word]
  simp only [one_mul, map_sum, wordNormalFormHom_single]
  simp [normalForm_eq_single_of_normal p N g hg κ hU _ (show SNormal hg [_] from trivial)]

theorem rankThreeNormalForms_holds : RankThreeNormalForms := by
  intro p _ hp g hg N w κ hκ
  have hg1 : 1 ≤ g := by omega
  have hU := normal_words_independent_mod_symplectic p hp g hg N w κ hκ
  refine ⟨hU, fun f => wordNormalFormHom_spec p N g hg1 κ hU f,
    fun d f hf => homogeneous_wordNormalFormHom p N g hg1 κ hU d f hf,
    fun n f hf => wordNormalFormHom_mem_wordWeightFiltration p N g hg1 κ hU w n f hf, normalProduct_eq_wordNormalFormHom_concat p N g hg1 κ,
    fun k a => normalProduct_single_rankThreeLetter p N g hg1 κ hU hg k a, fun M a => normalFormDerivation_single_letter p N g hg1 κ hU M a,
    ?_, ?_, fun m m' f hf f' hf' => normal_mul_mem_filtration p N g hg1 κ hU w m m' f hf f' hf', ?_, ?_⟩
  · intro M M' f
    simp only [normalFormDerivation, AddMonoidHom.comp_apply, leibniz_add_matrix, map_add]
  · intro c M f
    simp only [normalFormDerivation, AddMonoidHom.comp_apply, leibniz_smul_matrix, map_zsmul]
  · intro M n f hf
    exact wordNormalFormHom_mem_wordWeightFiltration p N g hg1 κ hU w n _ (leibniz_mem_wordWeightFiltration p w n M f hf)
  · intro M d f hf
    exact homogeneous_wordNormalFormHom p N g hg1 κ hU d _ (homogeneous_leibniz d M f hf)

end MagnusRankThree
end PadicSections
