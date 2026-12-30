import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.Chebotarev.ClassicalStatements
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspForms.RankinSelbergHypotheses
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryTransfer.ConductorBound
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CongruentFormsLowerBound.ConductorMonotone
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EllipticConjugatePlace.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.CuspidalRepresentation
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.LocalComponentExistence
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.LocalComponentUniqueness
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.SatakeReciprocity
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.Main
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.Intertwining
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.SmoothIrreducible
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.EllipticIsInduced
import Gln.ArtinConjecture.GaloisFields.PadicGroups.InducingDimension.Main
import Gln.ArtinConjecture.GaloisFields.PadicGroups.InducingDimension.LowerBound
import Gln.ArtinConjecture.GaloisFields.PadicGroups.InducingDimension.UpperBound
import Gln.ArtinConjecture.GaloisFields.PadicGroups.IsotypicMultiplicity.Main
import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentationCount.Main
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.EllipticSupercuspidal
namespace ArtinSoluble.X.A12.NeIn

theorem hy : UnitaryBaseChange.ClozelConjugateForm.Hy := have u := ArtinGalois.CuspFormRankinSelbergHypotheses.all.un
  ⟨u.up, u.down, u.inp, u.hp, u.gd, u.ida, u.cnt, u.landM, UnitaryBaseChange.loc, u.definiteFrameExists₂, UnitaryBaseChange.ClozelConjugateForm.rcj, u.seed, UnitaryBaseChange.ClozelConjugateForm.fincl, UnitaryBaseChange.ClozelConjugateForm.fld, UnitaryBaseChange.ClozelConjugateForm.wcj,
    UnitaryBaseChange.ClozelConjugateForm.sqc, UnitaryBaseChange.ClozelConjugateForm.hec⟩
theorem autD : ArtinGalois.AutomorphyLiftingGlobalData.AutomorphicFormsCorrespondence := ⟨d8.X2_holds.1, ArtinGalois.TopN3.nLocEx2_holds d8.X2_holds d8.Lent2_holds, ArtinGalois.TopN2.localComponentsUniqueOf_holds d8.X2_holds,
  ArtinGalois.TopN3.nSatRec2_holds d8.X2_holds d8.Lent2_holds, ArtinGalois.AutomorphyLiftingGlobalData.toCusp_holds⟩
theorem span : ArtinGalois.GL.SmoothEigenvectorAmongTranslates := ArtinGalois.GL.f_span_holds ArtinGalois.AutomorphyLiftingGlobalData.toCusp_holds
theorem ellConj : ArtinGalois.GL.EllConj := ArtinGalois.GL.f_conj_holds ArtinGalois.AutomorphyLiftingGlobalData.toCusp_holds span
open ArtinGalois.EllipticWhittakerLocal in
theorem e1 : ArtinGalois.EllipticPrimeRank.E1 :=
  have b := e1b_holds intertwining_centreCompact_holds ellipticSupercuspidalClaim_holds
  have d := typeDimensionOfBounds_holds typeDimensionLowerBoundClaim_holds typeDimensionUpperBoundClaim_holds
  compactInduction_assembly_holds ellipticSupercuspidalClaim_holds intertwining_centreCompact_holds b (elliptic_isCompactlyInduced_holds b) d (e1e_holds intertwining_centreCompact_holds) (e1f_holds (elliptic_isCompactlyInduced_holds b) d)

end ArtinSoluble.X.A12.NeIn
