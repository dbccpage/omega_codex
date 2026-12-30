import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Fibre
import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.LocalSystem

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.PadicSection
open SectionsAndComplements.FunctionField₂ Convolution

theorem middleConvolutionStep (hRR : RiemannRochStatement) (hCanon : Canon) (hRE : RiemannExistenceStatement) : MiddleConvolutionStep := by
  intro p _ X z _ hζ hz
  have : CurveTheory := ⟨hRR, hCanon, hRE⟩
  obtain ⟨S⟩ := Square.nonempty X
  obtain ⟨Z₀, θ, hZ₀, hz₀, hθ⟩ := S.exists_isTwist hζ hz
  choose! V hV using fun η (hη : IsPlace X.k η) => S.exists_isGauss hη
  choose! y hy hpow hdiv hequiv using fun η hη => hθ.exists_generatesFibre hζ (hV η hη)
  refine ⟨Z₀, y, hθ.isEtale, hZ₀, ⟨z, hz₀⟩, hpow, hdiv, hequiv, fun l _ Z hl hle hZ => ?_⟩
  obtain ⟨m, R, hR⟩ := hθ.exists_localSystems
    (fun _ _ h => (hθ.exists_generatesFibre hζ h).imp fun _ => And.left) l hl hle hZ
  exact ⟨m, R, fun η δ γ hη => hR η (V η) (y η) δ γ (hV η hη) (hy η hη)⟩

end MainClauses.AnabelianReciprocity.PadicSection
