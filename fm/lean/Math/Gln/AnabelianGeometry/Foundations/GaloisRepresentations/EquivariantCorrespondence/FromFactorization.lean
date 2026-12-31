import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.Automorphism
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.Eigenpart
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.MatrixForm
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.Injectivity
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.FromInjectivity
namespace PadicSections.G.LocalCurveModels
theorem HL_of_existsCorrespondenceForAutomorphism (hTM : ArtinSchreierPicard.TM) (hCJ : CorrespondenceStatementC) (hLA : LA) (hM0 : M0) (hMC : SourceDataMember) (hH : ExistsCorrespondenceForAutomorphism) : CoverMainStatement :=
  hl_isAwayFromConstantTerms_key hTM hCJ (correspondence_matrix_correction_of_commuting_matrix hLA (correspondence_commuting_matrix_of_equivariant hTM (exists_equivariant_correspondence_of_automorphism hTM (exists_normalised_torsion_automorphism_of_correspondence hM0 hMC hTM hH))))
end PadicSections.G.LocalCurveModels
