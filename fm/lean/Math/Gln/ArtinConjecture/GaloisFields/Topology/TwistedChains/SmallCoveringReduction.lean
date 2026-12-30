import Gln.ArtinConjecture.GaloisFields.Topology.TwistedChains.HomologousToStandard
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedSlabComparison

def TwistedCoverLabelSplit : Prop := ArtinGalois.FactorFourHomologousChains.RelZero4 → TwistedChainSlabIntegral → ArtinGalois.TwistedCoverLabelling.TwistedCoverLabelSmallConst

theorem twistedCoverLabelSplit_holds : TwistedCoverLabelSplit := fun hRZ hSS =>
  smallTwistedCoverOfRelZero_holds (homChgTw_of hRZ hSS) latCmp_holds

end ArtinGaloisProofs.TwistedSlabComparison
