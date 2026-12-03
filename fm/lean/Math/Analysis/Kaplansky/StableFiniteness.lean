import Analysis.Kaplansky.Main
import Analysis.Kaplansky.StableFiniteness.ScalarTower
import Analysis.Kaplansky.Regular.HilbertTensorModel
import Analysis.Kaplansky.Ultrapower.Polar
import Analysis.Kaplansky.Ultrapower.Maximal
import Analysis.Kaplansky.Ultrapower.PartialCorners
import Analysis.Kaplansky.Ultrapower.Wandering
import Analysis.Kaplansky.Ultrapower.MatrixDenseUnits
import Analysis.Kaplansky.StableFiniteness.SimpleTensor
import Analysis.Kaplansky.StableFiniteness.QuasitraceLoss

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
