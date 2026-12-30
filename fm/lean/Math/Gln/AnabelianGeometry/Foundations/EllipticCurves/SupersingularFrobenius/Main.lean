import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.SupersingularFrobenius.GenericPoint
import Gln.AnabelianGeometry.Foundations.EllipticCurves.SupersingularFrobenius.PrimeFieldReduction
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels

theorem supersingularFrobenius_holds (hPG : H.DegreeParallelogramLaw) (hHs : H.HasseRootNoTorsionStatement) : E4 := by
  intro l κ _ _ hl hl2 hc
  refine exists_isSupersingularParameter l hl (fun κ₀ _ _ hc₀ hF₀ => ?_) κ hc
  haveI := hc₀
  obtain ⟨a, ha, htor⟩ := hHs l κ₀ hl hl2 hc₀ hF₀
  obtain ⟨F, _, _, u₀, hG⟩ := (H.genericPointStatement₄_holds κ₀ a ha).1
  obtain ⟨haq, ε, hgen⟩ := genericPoint_nsmul_eq_frobenius_sq hPG hl hl2 ha htor hG
  exact ⟨a, ε, isSupersingularParameter_of_genericPoint hl ha haq hG ε hgen⟩

end PadicSections.G.LocalCurveModels
