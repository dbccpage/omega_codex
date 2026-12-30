import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.DoubleZerosFinite

namespace PadicSections
namespace G

open B V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem kaehlerDifferential_ne_zero_of_simple_pole (hF : IsFunField k F) {h : F} {H : HDiv k F} (hH : IsDivOf k F h H)
    {P : HPlace k F} (hP : H P = -1) : KaehlerDifferential.D k F h ≠ 0 := by
  obtain ⟨-, hunif, -, -, -, -, -⟩ := CBaseT_base k F hF
  obtain ⟨s, hs⟩ := hunif P
  obtain ⟨φ, hφ⟩ := laurentExpansion_at_places k F hF P s hs
  obtain ⟨u, hu, hc⟩ := laurentExpansion_auxiliary_holds k F hF P s φ hφ h
  have h1 := coeff_divisor_order_ne_zero hφ hH
  rw [hP] at h1
  have h2 : (φ u).coeff (-2) ≠ 0 := by
    rw [hc]
    norm_num
    exact h1
  have hu0 : u ≠ 0 := by rintro rfl; simp at h2
  have hds : KaehlerDifferential.D k F s ≠ 0 := Z.uniformizerDifferentialNeZero_of_riemannRoch₂ riemannRoch_form_divisor k F hF P s hs
  change O.dd h ≠ 0
  rw [hu]
  exact smul_ne_zero hu0 hds

end G
end PadicSections
