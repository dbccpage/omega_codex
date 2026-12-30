import Gln.Functoriality.TensorProducts.Assembly.Functoriality
import Gln.Functoriality.TensorProducts.Converse.Main
import Gln.Functoriality.TensorProducts.Niceness.Main
import Gln.Functoriality.TensorProducts.Niceness.OrderedBlockData
import Gln.Functoriality.TensorProducts.Assembly.SphericalInducingData
import Gln.Functoriality.TensorProducts.Transport.Twist
import Gln.Functoriality.TensorProducts.Transport.FieldIsomorphismParameters
namespace FontaineMazurTheory
theorem blocks_of (j : JacquetMapOnStandardModule) (e : ExactU) (m : SphericalComponentReplacement) : Blocks := ⟨autX_holds, j, blkEx, tensorDatumIsNice_holds, e, m, inducingDataSpherical_holds, sphericalConstituentParameter_holds, twC, trRep, trPar⟩
end FontaineMazurTheory
