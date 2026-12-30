import Gln.AnabelianGeometry.Foundations.MagnusRankThree.LinearData.BracketModP
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.LinearData.WordRotation
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankThreeNormalFormStatements

namespace PadicSections
namespace MagnusRankThree

open PadicSections.MagnusFiltration

theorem rankThreeLinearData_of_bracketValuedMap (hD : ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ) (hg : 3 ≤ g),
    ∀ d, 2 ≤ d → ∀ θ : (Fin 3 → ZMod p) →ₗ[ZMod p] ModPWordComb p (SL g),
      (∀ u, ∃ f ∈ rankThreeSymbolSubgroup g (by omega), M3Homog (d - 1) f ∧ θ u = wordBracket (rankThreeLetter g hg) u (wordCombModP p f)) →
      θ (Pi.single 0 1) = 0 →
      (d = 2 → ∃ c : ZMod p, ∀ u, θ u = c • wordBracket (rankThreeLetter g hg) u
        (letterSpanElement (rankThreeLetter g hg) (Pi.single 0 (1 : ZMod p)))) ∧
      (3 ≤ d → θ = 0)) : RankThreeLinearData := by
  intro p _ hp g hg w
  exact ⟨rankThreeLetter_injective g hg, fun f hf d => wordLengthPart_mem_rankThreeSymbolSubgroup _ f hf d, fun f hf n => wordWeightPart_mem _ w f hf n,
    fun f hf => mem_rankThreeSymbolSubgroup_of_prime_smul_mem _ p f hf, fun e c => single_letter_mem_rankThreeSymbolSubgroup _ e c, fun f hf => apply_nil_of_mem_rankThreeSymbolSubgroup _ f hf,
    fun u hu f hf hz => exists_eq_smul_of_wordBracket_eq_zero_modP p g hg u hu f hf hz,
    fun u hu d hd f hf hh hz => red_eq_zero_of_wordBracket_eq_zero p g hg u hu d hd f hf hh hz,
    eq_zero_of_forall_eq_wordBracket_letter p hp g hg, hD p hp g hg⟩

end MagnusRankThree
end PadicSections
