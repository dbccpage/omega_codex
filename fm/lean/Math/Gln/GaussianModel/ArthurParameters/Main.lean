import Gln.GaussianModel.ArthurParameters.TraceBound.Main
import Gln.GaussianModel.ArthurParameters.BaseChange.Main
import Gln.GaussianModel.ArthurParameters.Degeneration.Main
import Gln.GaussianModel.ArthurParameters.Degeneration.Orbifold.SquareAveraging
import Gln.GaussianModel.ArthurParameters.Spectrum.Main

namespace ArthurParameters

theorem ramanujan_conjecture_arthur_form : ArthurRamanujanSplitReductive := theoremA_of_higher_rank fun G rank => Bound.arthur rank (Change.baseChange G)

end ArthurParameters
