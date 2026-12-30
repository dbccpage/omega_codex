import Gln.ArtinConjecture.GaloisFields.Topology.InvariantFans.ProperOnRays
import Gln.ArtinConjecture.GaloisFields.Topology.EquivariantCells.OddPrimeTriangulation

set_option autoImplicit false

noncomputable section
namespace ArtinGalois.TFan
open Classical Pointwise

def PFanRays : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω : Set E) (G : Type) [Group G]
    (act : G →* (E ≃L[ℝ] E)), OpenCone Ω → ProperOnRays act Ω → ∃ P : Set (Finset E), IsPolyhedralFan Ω P ∧ IsInvariantPolyhedralFan act P

def FanJoinP : Prop := PFanRays → BarySub → Refine → FanExP

end ArtinGalois.TFan

namespace ArtinGalois.TSpace

def YFromFanP : Prop := ArtinGalois.TFan.FanExP → TriExists3

end ArtinGalois.TSpace
