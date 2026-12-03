import analysis.kaplansky.Main
import analysis.kaplansky.stable_finiteness.ScalarTower
import analysis.kaplansky.regular.HilbertTensorModel
import analysis.kaplansky.ultrapower.Polar
import analysis.kaplansky.ultrapower.Maximal
import analysis.kaplansky.ultrapower.PartialCorners
import analysis.kaplansky.ultrapower.Wandering
import analysis.kaplansky.ultrapower.MatrixDenseUnits
import analysis.kaplansky.stable_finiteness.SimpleTensor
import analysis.kaplansky.stable_finiteness.QuasitraceLoss

namespace OAI

section
noncomputable section
namespace KaplanskyConsequences

theorem stable_finiteness_bundle : StableFinitenessBundle :=
  ⟨simple_stable_tensor_counterexample_exists,reduced_quasitrace_loss_exists,
    trace_free_stably_finite_exists⟩

end KaplanskyConsequences
end
end

end OAI
