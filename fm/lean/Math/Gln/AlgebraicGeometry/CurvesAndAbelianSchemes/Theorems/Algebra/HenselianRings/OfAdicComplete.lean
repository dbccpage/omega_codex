import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_HenselianLocalRing_of_isAdicComplete_maximalIdeal

set_option autoImplicit false

universe u

theorem solution (R : Type u) [CommRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] : HenselianLocalRing R := by
  refine { is_henselian := fun f hf a₀ h₁ h₂ => ?_ }
  exact HenselianRing.is_henselian f hf a₀ h₁ (h₂.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)))
end S_HenselianLocalRing_of_isAdicComplete_maximalIdeal
end FermatProofs
end
section

set_option autoImplicit false

universe u
theorem HenselianLocalRing.of_isAdicComplete_maximalIdeal (R : Type u) [CommRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] : HenselianLocalRing R := by p2m_exact_reverting @_root_.FermatProofs.S_HenselianLocalRing_of_isAdicComplete_maximalIdeal.solution
end
