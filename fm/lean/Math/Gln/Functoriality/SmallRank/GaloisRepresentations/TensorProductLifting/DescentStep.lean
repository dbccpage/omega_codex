import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.KhareWintenberger
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.BaseCase
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.ChainOfCongruences
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.SupercuspidalBaseChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters

namespace PolarisedDeformation
theorem IsobaricInputs.de (I : IsobaricInputs) (g : GaloisRepresentationAtSplitPlace) : K.DescentAlongOneStep :=
  K.de I.smo I.glob I.ai I.desc I.p1 I.locS I.up g (ka.j0 I.glob I.wops I.desc I.inf I.p1)
theorem ChainHypotheses.core (X : ChainHypotheses) : M.Core := M.core X.S.up X.S.lo flMain X.attachedProperties_of_chain X.S.baseChangeSupercuspidalSplit_holds X.gt X.lg K.tyIrr X.g
  H.p92 irrTMain (eltMain X.R.fontaineLaffailleTame) X.htw X.kw X.move X.pbc X.tensorPropertyAutInvariant_holds X.tensor_lifting_descent_of_inputs X.link X.R.cor64
theorem ChainHypotheses.tt' (X : ChainHypotheses) (a : AutomorphicTensorProduct.WeakProductFinitePlacesNonunitary) (b : AutomorphicTensorProduct.SupportCharsFromGamma) (p : BaseChangeAndInduction.PatchI) : AutomorphicTensorProduct.TT :=
  X.tt X.core (X.S.seed X.g) a b p
end PolarisedDeformation
