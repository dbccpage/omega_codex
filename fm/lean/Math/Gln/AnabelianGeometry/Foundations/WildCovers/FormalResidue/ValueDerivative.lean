import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.WildCovers.FormalResidue.Statements

namespace PadicSections
namespace Y

open PowerSeries in
theorem derivative_subst_one_add_X_pow_identity {O : Type*} [CommRing O] (ε : O) (n : ℕ) (e H h : PowerSeries O)
    (hε : ε * ε = 1)
    (he : (1 + PowerSeries.X) * CompatibilityTheory.PowerSeries.derivative (R := O) e = ε • e)
    (hH : H + (ε * n) • ((1 + PowerSeries.X) * CompatibilityTheory.PowerSeries.derivative (R := O) H) =
      (ε * n) • ((1 + PowerSeries.X) * h)) :
    CompatibilityTheory.PowerSeries.derivative (R := O) (e * H.subst ((1 + PowerSeries.X) ^ n - 1 : PowerSeries O)) =
      e * h.subst ((1 + PowerSeries.X) ^ n - 1 : PowerSeries O) *
        ((n : PowerSeries O) * (1 + PowerSeries.X) ^ (n - 1)) := by
  set S : PowerSeries O := (1 + X) ^ n - 1 with hSdef
  have hc : constantCoeff S = 0 := by simp [hSdef]
  have hsub := HasSubst.of_constantCoeff_zero' hc
  have hdS : CompatibilityTheory.PowerSeries.derivative O S = (n : PowerSeries O) * (1 + X) ^ (n - 1) := by
    simp [hSdef]
  have hu : IsUnit (1 + X : PowerSeries O) := isUnit_iff_constantCoeff.mpr (by simp)
  have key := congrArg (fun f : PowerSeries O => f.subst S) hH
  have h1 : (1 : PowerSeries O).subst S = 1 := by
    rw [← coe_substAlgHom hsub, map_one]
  rw [subst_add hsub, subst_smul hsub, subst_smul hsub, subst_mul hsub, subst_mul hsub,
    subst_add hsub, h1, subst_X hsub] at key
  have h1S : 1 + S = (1 + X) ^ n := by simp [hSdef]
  rw [h1S] at key
  apply hu.mul_left_cancel
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_subst hsub, hdS]
  simp only [smul_eq_C_mul, map_mul] at key he
  have hn' : (n : PowerSeries O) = C (n : O) := (map_natCast C n).symm
  have hεC : C ε * C ε = (1 : PowerSeries O) := by rw [← map_mul, hε, map_one]
  have hP : (n : PowerSeries O) * (1 + X) ^ (n - 1) * (1 + X) = (n : PowerSeries O) * (1 + X) ^ n := by
    rcases n with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]; ring
  rw [hn'] at hP ⊢
  set HS := H.subst S
  set hS := h.subst S
  set dHS := (CompatibilityTheory.PowerSeries.derivative O H).subst S
  linear_combination HS * he + e * (dHS - hS) * hP + C ε * e * key -
    e * C (n : O) * (1 + X) ^ n * (dHS - hS) * hεC

end Y
end PadicSections
