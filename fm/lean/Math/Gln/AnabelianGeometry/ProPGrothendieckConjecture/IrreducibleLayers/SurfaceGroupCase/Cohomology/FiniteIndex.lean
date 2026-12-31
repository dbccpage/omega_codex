import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.InducedAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row

namespace ProPGrothendieck.IR
theorem irreducibleLayersFiniteIndex_of_gram (uv : UV) (fx : FX) (jm : SurfaceCohomologyMatrixStatement) (gi : SurfaceIrreducibleIffGram) : IrreducibleLayersFiniteIndex := fi_of_uv_kb_jm_gi uv (surfaceFoxMatrixProducts_of fx) jm gi
end ProPGrothendieck.IR
