import Mathlib
import Geometry.Cannon.PlaneTopology.HomeoPlane
import Geometry.Cannon.Boundary.BoundaryUniformComplementGraph
import Geometry.Cannon.Boundary.BoundaryUniformConnectedComplement
import Geometry.Cannon.PlaneTopology.ChartTameFaceCount
import Geometry.Cannon.PlaneTopology.BoundaryBallCover
import Geometry.Cannon.PlaneTopology.InteriorRadiusControl
import Geometry.Cannon.Boundary.BoundaryUniformRingPacking
import Geometry.Cannon.Uniformization.BoundaryUniformizationInputs
import Geometry.Cannon.Conformal.QuasiMobius
import Geometry.Cannon.Conformal.PlaneWeakQSBounded
import Geometry.Cannon.Actions.BoundaryAction

namespace OAI

/-! A group with a hyperbolic Cayley graph and spherical boundary admits a proper, cocompact action on hyperbolic three-space with finite kernel. -/

section
noncomputable section
namespace CannonRelease
universe u

theorem cannon (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (D : CayleyData G) (hthin : D.ThinTriangles)
    (hsphere : Nonempty (Boundary D ≃ₜ SphereTwo)) :
    ∃ ρ : G →* H3Isom, ProperAction ρ ∧ CocompactAction ρ ∧
      (ρ.ker : Set G).Finite := by
  obtain ⟨δ,hδ⟩ := hthin
  obtain ⟨φ⟩ := hsphere
  let _ := visualMetricSpace D hδ
  obtain ⟨ψ,hψ⟩ := boundary_quasiMobius_uniformizer D hδ φ
  exact boundary_uniformized_action D hδ ψ hψ
end CannonRelease

end
end

end OAI
