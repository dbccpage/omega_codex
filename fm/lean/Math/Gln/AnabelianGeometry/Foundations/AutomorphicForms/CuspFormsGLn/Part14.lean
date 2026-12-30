import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Chebotarev.Average
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
theorem cuspForm_auxiliary_holds : ChartPointsAndPlaces := by
  intro l _ ka K _ _ _ C _ S _ _ h _ _
  have hE := ConstantExtensionBaseChange.constant_extension_holds
  have hP := ConstantExtensionBaseChange.constantExtensionPoints_of_premises hE
  obtain ⟨T, hT⟩ := ConstantExtensionBaseChange.exists_finset_places_mem_iff (ka := ka) h.2.2.2.2.1
  obtain ⟨V₀, hV₀⟩ := (hP ka K C S T h hT).1
  have ex : ∀ z : ClosureCoordinateTuple C, ∃ V : P ka K, ∀ s, ValuationLiesOverPoint C s z → HE.below s = V.1 := fun z => by
    by_cases e : ∃ s, ValuationLiesOverPoint C s z
    · obtain ⟨s, a⟩ := e
      obtain ⟨V, b⟩ := ConstantExtensionBaseChange.exists_place_below_eq h a.1
      exact ⟨V, fun s' a' => (ConstantExtensionBaseChange.below_eq_of_ov h a' a).trans b⟩
    · exact ⟨V₀, fun s a => (e ⟨s, a⟩).elim⟩
  choose pl hpl using ex
  refine ⟨⟨V₀, (hT _).1 hV₀⟩, pl, hpl, fun n hn => ⟨ConstantExtensionBaseChange.finite_rationalChartPoints h hn, fun z hz => ?_, fun V a b => ?_⟩⟩
  · obtain ⟨s, hs, -⟩ := hz.1
    obtain ⟨a, b, c, -⟩ := TraceAveraging.pl h hn hz hs (hpl z s hs)
    exact ⟨a, b, c⟩
  · rw [← (ConstantExtensionBaseChange.ncard_rationalChartPoints_over_place hE hP h hn V).2 a b]
    congr 1; ext z
    refine and_congr_right fun hz => ⟨fun e => ?_, fun ⟨s, c, d⟩ => Subtype.ext ((hpl z s c).symm.trans d)⟩
    obtain ⟨s, hs, -⟩ := hz.1
    exact ⟨s, hs, e ▸ hpl z s hs⟩
end PadicSections.G.FunctionFieldLanglands.B2
