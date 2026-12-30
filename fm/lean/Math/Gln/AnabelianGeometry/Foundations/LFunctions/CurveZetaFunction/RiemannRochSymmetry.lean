import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.CurveZetaFunction.ClassSums

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem divisorClassPowerSum_riemannRoch_symm [Finite ka] (hbase : FunctionFieldBasicProperties ka K) (hfp : DivisorPlaceFiniteness ka K) {g : ℤ} {K0 : B.HDiv ka K}
    {om : (B.HPlace ka K → K) →ₗ[ka] ka} (hWD : WeilDifferentialData ka K g K0 om) (k : ℤ) :
    (Nat.card ka : ℚ) ^ g * (divisorClassPowerSum hbase hfp k : ℚ) =
      (Nat.card ka : ℚ) ^ (k + 1) * (divisorClassPowerSum hbase hfp (2 * g - 2 - k) : ℚ) := by
  have hq0 : (Nat.card ka : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := ka)).ne'
  have hRR := hWD.2.2.2.2.2.2.2
  have hK0 := hWD.2.1
  rw [divisorClassPowerSum, divisorClassPowerSum]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_nbij' (fun c => (K0 : DivisorClassGroup ka K) - c) (fun c => (K0 : DivisorClassGroup ka K) - c)
  · intro c hc
    rw [mem_divisorClassesOfDegree] at hc ⊢
    rw [map_sub, hc, divisorClassDegree_mk, hK0]
  · intro c hc
    rw [mem_divisorClassesOfDegree] at hc ⊢
    rw [map_sub, hc, divisorClassDegree_mk, hK0]; ring
  · intro c _; simp
  · intro c _; simp
  · intro c hc
    rw [mem_divisorClassesOfDegree] at hc
    have hmk : ((K0 - Quotient.out c : B.HDiv ka K) : DivisorClassGroup ka K) = (K0 : DivisorClassGroup ka K) - c := by
      rw [QuotientAddGroup.mk_sub, divisorClass_mk_out]
    have hL' := divisorClassDim_eq_finrank hbase hmk
    have hL := divisorClassDim_eq_finrank hbase (divisorClass_mk_out c)
    have hdeg : (Quotient.out c : B.HDiv ka K).deg = k := by
      rw [← divisorClassDegree_mk hbase, divisorClass_mk_out, hc]
    have hr := hRR (Quotient.out c)
    rw [hdeg, ← hL, ← hL'] at hr
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
    congr 1
    linarith

end FunctionFieldLFunctionRoots
end G
end PadicSections
