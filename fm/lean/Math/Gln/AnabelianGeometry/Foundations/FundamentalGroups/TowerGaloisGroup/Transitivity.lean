import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.GaloisOverBase
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity

noncomputable section

namespace PadicSections
namespace G

open B

theorem towerTransitiveOnPlaces_holds : TowerTransitiveOnPlaces := by
  intro k L A _ _ _ _ _ l S hb W W' hWW
  have hG : IsGalois L (twT k L A l S) := tower_isGalois k L A l S
  obtain ⟨σ, hσ⟩ := PadicSections.K.S3ValT.main L (twT k L A l S) hG W.1 W'.1 (fun a => by
    have h1 : algebraMap L _ a ∈ W.1 ↔ a ∈ W.1.comap (algebraMap L _) := Iff.rfl
    have h2 : algebraMap L _ a ∈ W'.1 ↔ a ∈ W'.1.comap (algebraMap L _) := Iff.rfl
    rw [h1, h2, hWW])
  refine ⟨σ, fun a => ?_⟩
  rw [← hσ (σ.symm a), AlgEquiv.apply_symm_apply]

end G
end PadicSections

end
