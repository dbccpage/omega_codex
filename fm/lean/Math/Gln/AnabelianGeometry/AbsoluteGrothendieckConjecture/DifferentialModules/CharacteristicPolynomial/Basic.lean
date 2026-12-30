import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Equivariance.PolynomialShift
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CharacteristicPolynomialLattice.Main

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open Polynomial
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {r : ℕ}

theorem point_na_smul_leibniz (y : Point CC μ0 r) (f : y.Ψ) (w : Fin r → y.Ψ) :
    y.na (f • w) = y.D f • w + f • y.na w := by
  funext i
  change y.D (f * w i) + (y.A.mulVec (f • w)) i = y.D f * w i + f * (y.D (w i) + y.A.mulVec w i)
  rw [Matrix.mulVec_smul, Derivation.leibniz]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem shifted_nabla_smul_leibniz (y : Point CC μ0 r) (x : CC) (f : y.Ψ) (w : Fin r → y.Ψ) :
    y.sh x (f • w) = y.D f • w + f • y.sh x w := by
  simp only [Point.sh, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, point_na_smul_leibniz,
    smul_sub, smul_add]
  rw [smul_comm x f w]
  abel

def normalisedShiftedNabla (y : Point CC μ0 r) (x l : CC) : Module.End CC (Fin r → y.Ψ) := l⁻¹ • y.sh x

theorem normalisedShiftedNabla_smul (y : Point CC μ0 r) (x l : CC) (f : y.Ψ) (w : Fin r → y.Ψ) :
    normalisedShiftedNabla y x l (f • w) = (l⁻¹ • y.D f) • w + f • normalisedShiftedNabla y x l w := by
  simp only [normalisedShiftedNabla, LinearMap.smul_apply, shifted_nabla_smul_leibniz, smul_add]
  rw [smul_assoc, smul_comm l⁻¹ f]

theorem shifted_nabla_eq_smul_normalised (y : Point CC μ0 r) (x l : CC) (hl : l ≠ 0) (w : Fin r → y.Ψ) :
    y.sh x w = l • normalisedShiftedNabla y x l w := by
  simp only [normalisedShiftedNabla, LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ hl, one_smul]

theorem normalisedShiftedNabla_pow (y : Point CC μ0 r) (x l : CC) (k : ℕ) : normalisedShiftedNabla y x l ^ k = l⁻¹ ^ k • y.sh x ^ k := by
  rw [normalisedShiftedNabla, _root_.smul_pow]

theorem norm_algebraMap_point (y : Point CC μ0 r) (c : CC) : ‖algebraMap CC y.Ψ c‖ = ‖c‖ := by
  rw [norm_algebraMap, norm_one, mul_one]

theorem norm_inv_smul_derivation_le (y : Point CC μ0 r) (l : CC) (f : y.Ψ) : ‖l⁻¹ • y.D f‖ ≤ (μ0 / ‖l‖) * ‖f‖ := by
  rw [norm_smul, norm_inv]
  rcases eq_or_ne ‖l‖ 0 with h | h
  · rw [h]; simp
  · have := y.D_le f
    rw [div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left this (by positivity)

end
end AbsoluteGrothendieck.DifferentialModuleFamily
