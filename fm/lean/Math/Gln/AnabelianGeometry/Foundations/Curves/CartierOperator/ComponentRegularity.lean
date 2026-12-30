import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.RegularityStatement
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.RegularOfOrderBound
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.OrderBoundOfRegular
import Gln.AnabelianGeometry.Foundations.Curves.KummerTower.Ramification
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.UnitConditionGeometric
import Gln.AnabelianGeometry.Foundations.WildCovers.FunctionFields.PlacesAndForms
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.PowerDecomposition
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.FrobeniusCharacterisation
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierValuations.SeriesUniqueness

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V PadicSections.Z

theorem component_regular_iff_order_bound : ComponentRegularIffOrderBound := by
  intro p l a k F E₁ E _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp2 hl hlp hpla hF hE1 hE c hadj f hcf hfin
    A B D hW hAB Df hDf θ Z hZ j hj g hg
  obtain ⟨-, hUF, hDF, -, -, -, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨-, hU1, hD1, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base k E₁ hE1
  obtain ⟨-, hUE, hDE, -, -, hdegE, -⟩ := PadicSections.V.CBaseT_base k E hE
  have : FiniteDimensional F E₁ :=
    Module.finite_of_finrank_pos (by rw [hfin]; exact pow_pos hl.pos _)
  have : FiniteDimensional E₁ E := Module.finite_of_finrank_pos (by rw [c.deg]; exact hl.pos)
  have hDIF : DerivIntegralOfIntegralOn k F := PadicSections.Y.derivIntegralOfIntegral_holds p k F hp hF
  have hDIE : DerivIntegralOfIntegralOn k E := PadicSections.Y.derivIntegralOfIntegral_holds p k E hp hE
  have hDtF : DUniformizerNeZeroOn k F := PadicSections.Y.uniformizer_differential_ne_zero_universe_zero p k F hp hF
  have hDtE : DUniformizerNeZeroOn k E := PadicSections.Y.uniformizer_differential_ne_zero_universe_zero p k E hp hE
  have hSpF : FormsSpannedByDUniformizerOn k F := PadicSections.Z.formsSpannedByDUniformizerImplication_holds.{0} p (PadicSections.K.frobenius_uniformizerPowersSpan_holds p) k F hp hF
  have hFIS : BoundedPoleFormsSpanEqOn k E := PadicSections.Z.boundedPoleFormsSpanEqUnconditional_holds.{0} p k E hp hE
  have hlk : (l : k) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k p] at h
    rcases hl.eq_one_or_self_of_dvd p h with h1 | h1
    · exact hp.one_lt.ne' h1
    · exact hlp h1.symm
  have ha : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0; rw [pow_zero] at hpla; have := hp.two_le; omega
    · exact h0
  have hla : l ^ a = l * l ^ (a - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hy : c.y ^ (l ^ a) = algebraMap E₁ E (algebraMap F E₁ f) := by
    rw [hla, pow_mul, c.pow, ← map_pow, hcf]
  have hf0 : f ≠ 0 := by
    intro h
    have hy0 : c.y ≠ 0 := BOrdRegOutF_y hl c.gen c.deg
    apply pow_ne_zero (l ^ a) hy0
    rw [hy, h, map_zero, map_zero]
  have hn : 0 < l ^ a := pow_pos hl.pos _
  constructor
  · intro hhol V
    obtain ⟨W, e, he, hek, hram⟩ :=
      kummerTower_ramification hUF hDF hU1 hD1 hUE hDE hdeg1 hdegE hl ha hlk c hadj hcf hfin hW hAB V
    exact order_bound_of_component_regular hUF hDF hUE hDE hDIF hDtF hSpF hDIE hDtE hFIS hn hy hf0 hDf hZ j hg V W
      he hek hram hhol
  · intro hineq
    exact component_mem_holo_of_order_bound hUF hDF hU1 hD1 hUE hDE hDIE hFIS hn hy hf0 hDf hZ j hg hineq

end G
end PadicSections
