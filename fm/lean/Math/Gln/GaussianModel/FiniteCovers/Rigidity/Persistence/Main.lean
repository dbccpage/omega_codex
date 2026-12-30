import Gln.GaussianModel.FiniteCovers.Rigidity.Persistence.Tower
import Gln.GaussianModel.FiniteCovers.Averages.Values.AmbientInstances
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Main

namespace FiniteCoverTheory.Stage
open GaussianFoundations Rigid Filter
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (S : Stage L Z)

theorem persists {M : Frame Z} (h : M.Integral S.T) (b : Function.Injective M.val) {E x} (i : IsIntegralIn S.T E (M.val x)) {ξ : ℕ → ℝ}
    (r : Tendsto ξ atTop atTop) {σ : ℕ → ℝ →+ ℝ} {Φ : C(Z, ℝ)} (n : Φ ≠ 0) (c : ConvergesTo S.T ξ (fun j z => σ j (M.val x z)) Φ) :
    Persists S.T E (M.val x) ξ σ := by
  have := S.ground.readings
  obtain ⟨R⟩ := SlidingFunctions.nonempty_digits L 2
  exact Persist.persists (Classical.arbitrary (Entropy.Leads R)) h b i r n c

end FiniteCoverTheory.Stage
