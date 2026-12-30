import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.LinearEstimateStatement
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.RankOneStatements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.RegularReduction

namespace PadicSections
namespace G
namespace V

open PadicSections.V

open B

section NP5

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem red_mem_place_of_regular_of_reductionOfUnits (hRU : Api_RedUnit5G.{0}) (hB : CurveBasicProperties.{0}) (hcl : ClosedRk1G E O)
    (hR : PerfectField (IsLocalRing.ResidueField O)) (G : GoodRed E O F Fb) (hND : G.NoDefect)
    (h : G.DegreeOnePlaceReductionUnique) (W' : HPlace (IsLocalRing.ResidueField O) Fb) (a : F) (ha : a ∈ G.A)
    (hreg : ∀ V : HPlace E F, G.RedAt V W' → a ∈ V.1) : G.red a ∈ W'.1 := by
  have := hcl.1
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hcl.2.2.2.1
  obtain ⟨-, hUF, hDF, -, -, hdegF, -⟩ := hB E F G.fun_F
  obtain ⟨-, hUb, -, -, -, -, -⟩ := hB (IsLocalRing.ResidueField O) Fb G.isFunField_reduction
  by_cases hlt : G.A.valuation a < 1
  · rw [(red_eq_zero_iff_valuation_lt_one G ha).2 hlt]; exact W'.1.zero_mem
  have ha1 : G.A.valuation a = 1 :=
    le_antisymm ((G.A.valuation_le_one_iff _).2 ha) (not_lt.1 hlt)
  have ha0 : a ≠ 0 := by intro h0; rw [h0, map_zero] at ha1; exact zero_ne_one ha1
  obtain ⟨D, hD⟩ := hDF a ha0
  have hred := hRU E O F Fb hcl hR G hND h a D ha ha1 hD (fun V _ => hdegF V)
  obtain ⟨τ, hτ⟩ := hUb W'
  have hv := hred W' τ hτ
  have hn : 0 ≤ G.redDiv2 h D W' := by
    rw [redDiv_applyG G h hdegF]
    refine Finset.sum_nonneg fun V _ => ?_
    split_ifs with hVW
    · obtain ⟨π, hπ⟩ := hUF V
      have hRA : G.RedAt V W' := by
        rw [← hVW]; exact (h V (hdegF V)).1.choose_spec.1
      exact exponent_nonneg_of_mem_place hπ (hD V π hπ) (hreg V hRA)
    · exact le_rfl
  rw [← W'.1.valuation_le_one_iff, hv]
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hn
  rw [hm, zpow_natCast]
  exact pow_le_one₀ zero_le hτ.1.le

end NP5

end V
end G
end PadicSections
