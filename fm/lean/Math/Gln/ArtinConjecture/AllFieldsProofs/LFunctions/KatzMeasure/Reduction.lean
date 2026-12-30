import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.Cocycle
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.ExistenceFromCocycle
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.EulerGammaProducts
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.Values
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.TwistDensity
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.HeckeCharacter
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.CriticalCharacter
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.Determination
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.Main
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzNormRelation.EulerProduct
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzNormRelation.Main
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.RayClassCompactness
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.LValues
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.Main
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.GroupDeterminant
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.ExistenceStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.Lemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.Z.Final
open ArtinAllFieldsProofs.Z
theorem target_of (hEp : B.HeadEulerProdJoin) (hGp : B.HeadGammaProdJoin)
    (hr : B.InputRec) (ht : B.InputTate) (hl : B.InputLocIndex) : Target :=
  have hd : U.HeadDetermined := ArtinAllFieldsProofs.Z.U.headDeterminedJoin_holds ArtinAllFieldsProofs.Z.U.headProfinite_holds ArtinAllFieldsProofs.Z.U.headVal_holds ArtinAllFieldsProofs.Z.U.headDense_holds
    ArtinAllFieldsProofs.Z.U.headHecke_holds ArtinAllFieldsProofs.Z.U.headLambda_holds
  join (X.joinExist (X.signed_interpolating_measure_of_cocycle cocycle1 interpolatingMeasureOfCocycle_holds) ArtinAllFieldsProofs.Z.U.headProfinite_holds ArtinAllFieldsProofs.Z.U.headVal_holds) (ArtinAllFieldsProofs.Z.U.headUniqueJoin_holds hd)
    (ArtinAllFieldsProofs.Z.A.headNormJoin_holds ArtinAllFieldsProofs.Z.U.headProfinite_holds ArtinAllFieldsProofs.Z.U.headVal_holds hd ArtinAllFieldsProofs.Z.A.headEuler_holds)
    (ArtinAllFieldsProofs.Z.B.headArtinJoinT_holds hr ht ArtinAllFieldsProofs.Z.U.headProfinite_holds ArtinAllFieldsProofs.Z.U.headVal_holds hd ArtinAllFieldsProofs.Z.B.headCrit_holds
      (ArtinAllFieldsProofs.Z.B.headLJoin_holds ArtinAllFieldsProofs.Z.B.headCount_holds (eulerProd hEp) (gammaProd hGp hl)) ArtinAllFieldsProofs.Z.B.headTwistProd_holds)
end ArtinAllFieldsProofs.Z.Final
