import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.HasseJets.JetOrder
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.HasseJets.PolynomialLength
import Gln.AbelianVarieties.MumfordTate.TateForms.Assembly.AbelianFamily.ArithmeticLemmas
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.HasseJets.PresentationPart01
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.HasseJets.PresentationPart03

open MvPolynomial
namespace MumfordTateTateForms.LU
theorem polynomialPresentation_holds : PolynomialPresentation := by
  intro V P T _ _ _ _ d B f W
  obtain ⟨c, hc⟩ := hasseJet_presentation_first_part V P T B f W
  refine ⟨c, PresentationVariable W none, ⟨_, rfl⟩, ?_⟩
  filter_upwards [hasseJet_presentation_second_part V P T d B f W, Filter.eventually_ge_atTop 1] with κ hB hκ
  intro K _ θ N a ε hN hf hf1 hNs hεs has
  obtain ⟨h1, h2, h3⟩ := hc κ hκ K θ N a ε hN hf1 hNs hεs has
  refine ⟨PresentationValue W θ N (f.derivative.aeval θ) κ a, fun u hu => presentationValue_of_notMem_range W _ _ _ _ _ hu,
    presentationValue_presentationVariable W _ _ _ _ _ none, h1, h2, h3, ?_⟩
  intro g hg hx
  exact hB K θ N a ε hN hf hf1 hNs hεs has g hg hx

end MumfordTateTateForms.LU
