import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AutomorphismLift.Defs
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.GaloisDefs02

noncomputable section

namespace PadicSections
namespace G

theorem stable_residue_aut_lift_of_residue_surjective (h : DecompositionGroupSurjectsOnResidue) : ResidueAutomorphismLiftsToGalois := by
  intro L N _ _ _ _ _ V _ φ hφ
  obtain ⟨_, hs⟩ := h L N V
  let _ := (grdResGalMap (K := L) V).toAlgebra
  let τ : IsLocalRing.ResidueField V ≃ₐ[IsLocalRing.ResidueField (V.comap (algebraMap L N))]
      IsLocalRing.ResidueField V :=
    { φ with
      commutes' := fun r => by
        obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
        exact hφ x.1 x.2 }
  obtain ⟨σ, _, hσ⟩ := hs τ
  exact ⟨σ, fun a h' => hσ a a.2 h'⟩

end G
end PadicSections
