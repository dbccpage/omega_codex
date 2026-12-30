import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolFiltration.LetterSpan
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolFiltration.DegreeOnePart

namespace PadicSections
namespace MagnusRankThree

open MagnusFiltration

theorem s3filtC : AdaptedNormalWords → RankThreeSymbolFiltration := by
  intro hR p _ hp g hg F _ _ x hF ab hc hadd hx κ hκ w r hwr sg hsg
  exact ⟨digitSymbol_mul_sub_add_mem hR p hp g hg F x hF κ hκ w r hwr sg hsg,
    digitSymbol_mem_iff_mem_surfaceMagnusStep hR p hp g hg F x hF κ hκ w r hwr sg hsg,
    digitSymbol_sub_succ_mem hR p hp g hg F x hF κ hκ w r hwr sg hsg,
    exists_symbol_sub_smul_letterSpanElement_mem hR p hp g hg F x hF κ hκ w r hwr sg hsg,
    symbol_degree_one_congr_abelianization p g hg F x hF ab hc hadd hx κ w r hwr sg hsg⟩

end MagnusRankThree
end PadicSections
