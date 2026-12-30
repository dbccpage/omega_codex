import Gln.AnabelianGeometry.PadicSection.Covers.Main
import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Dimension
import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.DiscExistence
import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.FixedPoint
import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Vanishing

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.PadicSection
open Forms Covers

theorem resolutionStep : ResolutionStep := by
  refine fun p _ X hp hX => hasResolution_of_forms hp fun z hz => ?_
  obtain ⟨Y, v, g, Γ, γ, c, _, Φ, hrat, hΦ, -, hY⟩ := exists_heisenbergCover hp hX hz
  have smooth : IsSmoothAt X v Y := ⟨_, Φ, hΦ⟩
  have good := hY.good
  have betti : HasBettiNumbers Y g := ⟨rank_cohomology good.isEtale good.genus_eq,
    fun _ => finrank_invariants_le good.isEtale good.genus_eq⟩
  have rank : PRankAtMost X Y v g := fun Z n χ hZ hχ h₁ h₂ => Nat.cast_le.1 <|
    (rankBoundStep p X v Y n χ smooth hχ ⟨⟨Z, hZ, h₁⟩, h₂⟩).trans_eq good.genus_eq
  exact hY.exists_form betti rank cartierStep (good.hasResidueDiscs genericFibreStep smooth) hrat
    zerosStep

end MainClauses.AnabelianReciprocity.PadicSection
