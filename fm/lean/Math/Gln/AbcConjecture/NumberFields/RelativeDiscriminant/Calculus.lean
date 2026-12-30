import Gln.AbcConjecture.Foundations.Places.ArithmeticDataOfModel
import Gln.AbcConjecture.NumberFields.LiouvilleRule.Model
import Gln.AbcConjecture.NumberFields.AllDegrees.WittEmbeddings.KernelPrime
import Gln.AbcConjecture.NumberFields.AllDegrees.WittEmbeddings.ResidueMapLift
import Gln.AbcConjecture.NumberFields.AllDegrees.WittEmbeddings.PairCount
import Gln.AbcConjecture.NumberFields.AllDegrees.FieldExtension.FrobeniusLaw
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.Main
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Main
import Gln.AbcConjecture.NumberFields.AllDegrees.ScaleSystems.Level.Main
import Gln.AbcConjecture.NumberFields.AllDegrees.GeometryOfNumbers.ReducedIntegralBasis
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.SharpDegreeExistence
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.RemovalExistence
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Main
import Gln.AbcConjecture.NumberFields.AllDegrees.TwoParameters.Main
import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.ProductFormula

namespace AbcNumberFields.Relative
open AbcFoundations AbcNumberFields.DegreeFree

theorem calculusBelow : CalculusBelow := fun _ _ hn hb => Two.calcOneBelow_calculusFactor (fun F _ _ T s m J hyp one hJ =>
  Layer.Bounded.slopeLaws_of (existsFrobeniusArith (G.modelExists.elim arith_of_model)) Layer.Bounded.existsSharpDegree_holds
    Laws.numberFieldModelLaws_holds
    (pairCountOf pairPrime pairLift) existsGoodBasis existsRemovalData (continuedLevelOf Continued.existsContinued)
    Layer.Bounded.pairIntervalFacts_holds Layer.Bounded.stages F T s m J hyp one (by rwa [Layer.Bounded.sumLevel, add_comm])) hn hb

end AbcNumberFields.Relative
