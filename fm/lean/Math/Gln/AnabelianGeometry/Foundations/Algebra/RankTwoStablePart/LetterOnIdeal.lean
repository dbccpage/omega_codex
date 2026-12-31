import Gln.AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.Letters
import Gln.AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.InvariantIdeal

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem letterOperator_X_sub_C_pow_mul (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (d : SiV X) (hd : (d 2).val = qq X - 1)
    (κ : ℕ) (Q : (BaseWittLevelRing X om κ)[X]) :
    TVk X om κ d ((Polynomial.X - C (cK X om κ)) ^ (qq X ^ (κ - 1)) * Q) =
      (Polynomial.X - C (cK X om κ)) ^ (qq X ^ (κ - 1)) *
        contract (qq X) ((Polynomial.X ^ (d 0).val * (Polynomial.X - 1) ^ (d 1).val) ^ (qq X ^ (κ - 1)) * Q) := by
  obtain ⟨f, hf, hqf⟩ := exists_qq_eq_prime_pow X hX
  show contract (positiveFieldSize X) (ThreePointPowerPolynomial X om κ d * _) = _
  rw [qv_eq_qq_of_srcAx X hX om, ThreePointPowerPolynomial, hd]
  have hr : cK X om κ ^ (p ^ f) = cK X om κ := by rw [← hqf]; exact cK_pow_qq X hX om κ
  have := contract_X_sub_C_pow_mul_pow p f hf (cK X om κ) hr κ (prime_pow_kappa_eq_zero_Wv X om κ)
    (Polynomial.X ^ (d 0).val * (Polynomial.X - 1) ^ (d 1).val) Q
  rw [← hqf] at this
  exact this

theorem letterOperator_X_sub_one_pow_mul (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (d : SiV X) (hd : (d 1).val = qq X - 1)
    (κ : ℕ) (Q : (BaseWittLevelRing X om κ)[X]) :
    TVk X om κ d ((Polynomial.X - C 1) ^ (qq X ^ (κ - 1)) * Q) =
      (Polynomial.X - C 1) ^ (qq X ^ (κ - 1)) *
        contract (qq X) ((Polynomial.X ^ (d 0).val * (Polynomial.X - C (cK X om κ)) ^ (d 2).val) ^ (qq X ^ (κ - 1)) * Q) := by
  obtain ⟨f, hf, hqf⟩ := exists_qq_eq_prime_pow X hX
  show contract (positiveFieldSize X) (ThreePointPowerPolynomial X om κ d * _) = _
  rw [qv_eq_qq_of_srcAx X hX om, ThreePointPowerPolynomial, hd]
  have hr : (1 : BaseWittLevelRing X om κ) ^ (p ^ f) = 1 := one_pow _
  have := contract_X_sub_C_pow_mul_pow p f hf (1 : BaseWittLevelRing X om κ) hr κ (prime_pow_kappa_eq_zero_Wv X om κ)
    (Polynomial.X ^ (d 0).val * (Polynomial.X - C (cK X om κ)) ^ (d 2).val) Q
  rw [← hqf] at this
  rw [← this, map_one]
  congr 2
  ring

end Hzk
end G
end PadicSections
