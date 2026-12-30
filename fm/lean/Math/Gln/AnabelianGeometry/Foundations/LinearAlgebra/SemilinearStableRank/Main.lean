import Gln.AnabelianGeometry.Foundations.LinearAlgebra.SemilinearStableRank.SubquotientStablePart
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.SemilinearStableRank.MatrixFormula
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.SemilinearStableRank.CompositionSymmetry
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.SemilinearStableRank.CharacteristicPolynomial

namespace PadicSections
namespace G

theorem stableRank_all : SemilinearStableRank := by
  intro k _ σ V _ _ _ T hT
  refine ⟨stableRank_core k σ V T hT, fun b m hm => stableRank_mat k σ V T hT b m hm,
    stableRank_sub k σ V T hT, ?_, stableRank_char k σ V T hT⟩
  intro V' _ _ _ τ ρ A B hA hB
  exact stableRank_swap k V V' τ ρ A B hA hB

end G
end PadicSections
