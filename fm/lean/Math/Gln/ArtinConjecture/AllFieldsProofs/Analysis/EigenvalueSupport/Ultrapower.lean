import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamiliesDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Patching.LimitDefs
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.SeparatedUltrapower
set_option autoImplicit false

namespace ArtinAllFieldsProofs.InducedTowerSupport
open ArtinAllFields.EF
variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.L.PField p}

theorem ultrapower_diagonal_bijective (B : EveryFieldAutomorphy.Dom E) : Function.Bijective (fun a : B => ArtinAllFields.Pat.ultraLimitHom B.R fun _ => a) :=
  Ultra.bijective_twice B.R

end ArtinAllFieldsProofs.InducedTowerSupport
