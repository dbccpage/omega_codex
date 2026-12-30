import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorsModPrime.SumZeroLift
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.DivisorFromOrders
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero

namespace PadicSections
namespace G
open B

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem deg_eq_zero_of_isDivOf₂ (h : IsFunField k F) {f : F} {D : HDiv k F} (hf : f ≠ 0)
    (hD : IsDivOf k F f D) : HDiv.deg D = 0 := by
  have hdp : V.PrincipalDivisorDegreeZero₄.{0} := V.principalDegreeZeroOfBaseFacts_holds V.CBaseT_base K.riemannRoch_algClosed
  exact hdp k F h D ⟨f, hf, hD⟩

theorem divisorReductionMod_mem_sumZeroFinsupp₂ (h : IsFunField k F) (l : ℕ) {f : F} {D : HDiv k F} (hf : f ≠ 0)
    (hD : IsDivOf k F f D) : DivisorReductionMod k F l D ∈ SumZeroFinsupp (HPlace k F) (ZMod l) :=
  divisorReductionMod_mem_sumZeroFinsupp l (K.place_deg_eq_one_of_isAlgClosed₄ h) (deg_eq_zero_of_isDivOf₂ h hf hD)

theorem mem_divisible_iff_divisorRed_eq_zero (h : IsFunField k F) (l : ℕ) {f : F} {D : HDiv k F} (hf : f ≠ 0)
    (hD : IsDivOf k F f D) : f ∈ AUl k F l ↔ DivisorReductionMod k F l D = 0 := by
  rw [divisorReductionMod_eq_zero_iff]
  constructor
  · rintro ⟨-, E, hE⟩
    exact ⟨E, K.HyperellipticPrincipalDivisors.div_unique (K.exists_isUnif_of_isFunField₄ h) hD hE⟩
  · rintro ⟨E, rfl⟩
    exact ⟨hf, E, hD⟩

end G
end PadicSections
