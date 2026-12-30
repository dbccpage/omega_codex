import Gln.AutomorphicForms.GeneralLinear.AllFields.LiftsAndProducts
import Gln.AutomorphicForms.GeneralLinear.AllFields.DegreeOneField

namespace GeneralLinearForms

open GeneralLinearForms.Main.Top in
theorem allFields : GeneralLinearForms.Main.EveryPlaceOfFunctorialityAndTransfers :=
  GeneralLinearForms.AllFields.main' (GeneralLinearForms.AllFields.real s_RecurrencesAndSeparation_St_cs s_RecurrencesAndSeparation_St_sq
    cyclotomic_degree_one_place_exists s_RecurrencesAndSeparation_St_pt)

end GeneralLinearForms
