import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Factors.Polarisations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Factors.StrictTransform
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Factors.Boundary

namespace FormsAsCovers.Summit.Joint

theorem isDeep {G : Main.Given} (far : EventuallyOnAllWings G fun _ _ _ _ _ _ w => HasFarBound w) (torsion : EventuallyOnAllWings G fun _ _ _ _ _ _ w => HasTorsionBound w) :
    EventuallyOnAllWings G fun C _ _ _ _ _ w => w.IsDeep C.bandData :=
  ((torsion.mp eventuallyOnAllWings_hasBoundary).mp (far.mp eventuallyOnAllWings_hasLineBounds)).mp eventuallyOnAllWings_isDeep

end FormsAsCovers.Summit.Joint
