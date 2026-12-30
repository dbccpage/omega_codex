import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.RankBound
set_option autoImplicit false
namespace ArtinGalois.Fam
theorem directSummandOfParts_holds : ArtinGalois.Fam.DirectSummandOfParts := by
  unfold ArtinGalois.Fam.DirectSummandOfParts
  intro ha hb hc ops gs h44 pu opf uw gp fin ups hh lb idp
  exact hb ops gs opf uw gp (ha ops gs pu) (hc ops h44 fin ups hh lb idp)
end ArtinGalois.Fam
