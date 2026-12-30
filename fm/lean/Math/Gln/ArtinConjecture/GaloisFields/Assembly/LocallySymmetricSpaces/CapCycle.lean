import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.StraightSimplexDeRhamMap
import Gln.ArtinConjecture.GaloisFields.Topology.CapProduct.Cycle
import Gln.ArtinConjecture.GaloisFields.Analysis.StokesOnSimplices.ClosedForms
set_option autoImplicit false

theorem ArtinGalois.Z.capCyc_holds : ArtinGalois.Z.CapCyc := ArtinGalois.Z.capCycJ_holds ArtinGalois.Z.deRhamCochainIsCocycle_holds
