import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoGenus.OrderBound
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoGoodReduction.GenusStatement
import Gln.AnabelianGeometry.Foundations.Curves.LiftingChoices.DimensionBounds

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem kloostermanCurveDegreeGenus_holds : KloostermanCurveDegreeGenus := by
  intro K _ _ _ a ha Y _ _ z y hz hy hgen
  have hF := isFunField_of_kloosterman_equation hz hy hgen
  obtain ⟨hrk, P0, Pi, hd⟩ := kloosterman_finrank_two_and_exists_polePair ha hz hy hgen
  refine ⟨hF, hrk, ?_⟩
  obtain ⟨g, hg⟩ := (PadicSections.V.CBaseT_base K Y hF).1
  obtain ⟨-, hunif, -, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base K Y hF
  have hne : P0 ≠ Pi := hd.1
  have hm : (11 : ℤ) ≤ (g : ℤ) + 11 := by omega
  have hdeg : HDiv.deg (KloostermanPoleDivisor P0 Pi ((g : ℤ) + 11)) = 4 * ((g : ℤ) + 11) := by
    unfold KloostermanPoleDivisor
    rw [hDiv_deg_add, hDiv_deg_single_eq_of_deg_one hdeg1, hDiv_deg_single_eq_of_deg_one hdeg1]
    ring
  have hRR := riemannRoch_finrank_LSp_of_isGenus hF hg (KloostermanPoleDivisor P0 Pi ((g : ℤ) + 11)) (by rw [hdeg]; omega)
  have hle := lSp_kloostermanPoleDivisor_le_span_kloostermanMonomial hz hy hgen hrk hd ((g : ℤ) + 11)
  have hge : Submodule.span K (Set.range fun x : (KloostermanExponentSet ((g : ℤ) + 11)) => KloostermanMonomial z y x) ≤
      LSp (KloostermanPoleDivisor P0 Pi ((g : ℤ) + 11)) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact Submodule.subset_span (inL_kloostermanPoleDivisor_kloostermanMonomial hy hd _ x.1 x.2)
  have heq := le_antisymm hle hge
  obtain ⟨t, ht⟩ := hunif Pi
  have hfr := finrank_span_kloostermanMonomial ht (hd.2.2.2.2.2.1 t ht) hm
  rw [← heq, hRR, hdeg] at hfr
  have hg21 : (g : ℤ) = 21 := by omega
  rw [← hg21]
  exact hg

end G
end PadicSections
