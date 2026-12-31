import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerInstance.AbelianisationStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Transitivity

noncomputable section

namespace PadicSections
namespace G
namespace CcGFiveH

open B

theorem placeComap_holds : TowerPlacesConjugate₂ := by
  intro k L A _ _ _ _ _ l S _ _ W W' hWW
  have hG : IsGalois L (twT k L A l S) := tower_isGalois k L A l S
  obtain ⟨σ, hσ⟩ := PadicSections.K.S3ValT.main L (twT k L A l S) hG W.1 W'.1 (fun a => by
    have h1 : algebraMap L _ a ∈ W.1 ↔ a ∈ W.1.comap (algebraMap L _) := Iff.rfl
    have h2 : algebraMap L _ a ∈ W'.1 ↔ a ∈ W'.1.comap (algebraMap L _) := Iff.rfl
    rw [h1, h2, hWW])
  refine ⟨σ, fun a => ?_⟩
  exact hσ a

end CcGFiveH
end G
end PadicSections
