import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.Reconstruction.FieldMaps

namespace PadicSections
namespace G

theorem e0_of_all_blocks (hK : BlockK) (hC : BlockC) (hH : BlockH) (hM : BlockM) (hT : BlockT)
    (hL : BlockL) (hG : BlockG) (hP : BlockP) : E0 :=
  e0_of_blocks hK (blockCG_of hC hH hM hT hL hG) hP

end G
end PadicSections
