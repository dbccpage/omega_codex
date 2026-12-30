import Gln.GaussianModel.FiniteCovers.MainTheoremPart04
import Gln.GaussianModel.FiniteCovers.Assembly.Reciprocity
import Gln.GaussianModel.FiniteCovers.Assembly.CentralScalars
import Gln.GaussianModel.FiniteCovers.Converse.Main

namespace FiniteCoverTheory.Main
open Statement

theorem reciprocity : Covers.Reciprocity := Join.reciprocity

theorem one_prime : Covers.OnePrime := Join.onePrime

theorem integral : Covers.Integral := Join.integral

theorem central : Covers.Central := Join.central

theorem motivic : Covers.Motivic := Join.motivic

theorem conjugates : Covers.Conjugates := Join.conjugates

end FiniteCoverTheory.Main
