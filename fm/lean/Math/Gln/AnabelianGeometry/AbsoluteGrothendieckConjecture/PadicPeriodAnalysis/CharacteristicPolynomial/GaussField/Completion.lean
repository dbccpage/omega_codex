import Mathlib

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.TateSliceCompletion

open UniformSpace UniformSpace.Completion

noncomputable section

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]

theorem compl_norm_add_le (x y : Completion K) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  induction x, y using induction_on₂ with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih a b =>
    rw [← coe_add, norm_coe, norm_coe, norm_coe]
    exact IsUltrametricDist.norm_add_le_max a b

instance compl_ultra : IsUltrametricDist (Completion K) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (compl_norm_add_le K)

instance completionNontriviallyNormedField : NontriviallyNormedField (Completion K) where
  __ : NormedField (Completion K) := inferInstance
  non_trivial := by
    obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm K
    exact ⟨(x : Completion K), by rw [norm_coe]; exact hx⟩

theorem compl_isometry : Isometry ((↑) : K → Completion K) :=
  UniformSpace.Completion.coe_isometry

theorem compl_dense : DenseRange ((↑) : K → Completion K) :=
  UniformSpace.Completion.denseRange_coe

def valuedFieldCompletionHom : K →+* Completion K := UniformSpace.Completion.coeRingHom

theorem valuedFieldCompletionHom_norm (x : K) : ‖valuedFieldCompletionHom K x‖ = ‖x‖ := norm_coe x

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.TateSliceCompletion
