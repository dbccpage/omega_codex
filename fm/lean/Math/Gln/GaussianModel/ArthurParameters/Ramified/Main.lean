import Gln.GaussianModel.ArthurParameters.Degeneration.Main
import Gln.GaussianModel.ArthurParameters.Degeneration.Orbifold.SquareAveraging
import Gln.GaussianModel.ArthurParameters.Ramified.HeckeBound
import Gln.GaussianModel.ArthurParameters.Ramified.Steinberg.Main
import Gln.GaussianModel.ArthurParameters.Ramified.Tempered.Main

namespace ArthurParameters

theorem generic_tempered_of_iwahori_fixed : GenericIwahoriTemperedness := Ramified.theoremF_of_decay fun G => Ramified.decay G fun _ => Ramified.heckeBound

end ArthurParameters
