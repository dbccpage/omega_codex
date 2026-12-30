import Gln.AnabelianGeometry.TeichmullerForms.Assembly
import Gln.AnabelianGeometry.TeichmullerForms.Hecke.AndrePinkZannier
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.RiemannExistence
import Gln.AbelianVarieties.UniformBounds.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms

theorem spectralDecomposition : SpectralDecomposition :=
  have := Rigidity.riemannExistence
  spectralDecomposition_of_library (AbelianUniformBounds.lat_of AbelianUniformBounds.leaves) Hecke.orbitInputs

end MainClauses.AnabelianReciprocity.Forms
