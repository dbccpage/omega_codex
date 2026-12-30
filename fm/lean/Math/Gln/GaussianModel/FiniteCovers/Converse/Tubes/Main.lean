import Gln.GaussianModel.FiniteCovers.Converse.Tubes.Parameters

namespace FiniteCoverTheory.Converse.Scene
open GaussianFoundations

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (S : Scene L Z)

instance hasTubes : S.HasTubes := Tubes.hasTubes S

end FiniteCoverTheory.Converse.Scene
