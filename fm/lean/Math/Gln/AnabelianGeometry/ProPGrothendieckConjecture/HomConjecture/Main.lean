import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.MainReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.DifferentialForms.Main

namespace ProPGrothendieck
theorem hv_holds : UnramifiedOnModelStatement := homConjecture_of_padicConstants (padicConstantsStatements_of_form_statements fun p _ => let ⟨u, _, v, w, x, y⟩ := differential_forms_all_statements p; ⟨u, v, w, x, y⟩)
end ProPGrothendieck
