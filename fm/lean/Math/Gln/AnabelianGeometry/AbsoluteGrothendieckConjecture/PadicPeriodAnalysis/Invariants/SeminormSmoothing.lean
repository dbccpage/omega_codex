import Mathlib

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm

open Filter Topology

noncomputable section

section

variable {E : Type*} [Field E] (μ : RingSeminorm E) (hμ1 : μ 1 = 1)
include hμ1

theorem smoothingFun_one_eq_one : smoothingFun μ 1 = 1 := by
  apply tendsto_nhds_unique (tendsto_smoothingFun_of_map_one_le_one μ hμ1.le 1)
  refine tendsto_const_nhds.congr fun n => ?_
  simp [smoothingSeminormSeq, hμ1]

theorem smooth_ne_zero (hna : IsNonarchimedean μ) {x : E} (hx : x ≠ 0) :
    smoothingFun μ x ≠ 0 := by
  intro h0
  have h := map_mul_le_mul (smoothingSeminorm μ hμ1.le hna) x x⁻¹
  rw [mul_inv_cancel₀ hx] at h
  change smoothingFun μ 1 ≤ smoothingFun μ x * smoothingFun μ x⁻¹ at h
  rw [smoothingFun_one_eq_one μ hμ1, h0, zero_mul] at h
  exact absurd h (by norm_num)

end

theorem smoothingFun_smul {L E : Type*} [NontriviallyNormedField L] [Field E] [Algebra L E]
    (μ : RingSeminorm E) (hμ1 : μ 1 = 1) (hsm : ∀ (c : L) (x : E), μ (c • x) = ‖c‖ * μ x)
    (c : L) (x : E) : smoothingFun μ (c • x) = ‖c‖ * smoothingFun μ x := by
  apply tendsto_nhds_unique (tendsto_smoothingFun_of_map_one_le_one μ hμ1.le (c • x))
  refine ((tendsto_smoothingFun_of_map_one_le_one μ hμ1.le x).const_mul ‖c‖).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := by omega
  simp only [smoothingSeminormSeq]
  rw [smul_pow, hsm, norm_pow, Real.mul_rpow (pow_nonneg (norm_nonneg _) _) (apply_nonneg μ _), one_div,
    Real.pow_rpow_inv_natCast (norm_nonneg _) hn0]

theorem smoothingFun_mul_and_eq_zero (L E : Type*) [NontriviallyNormedField L] [IsUltrametricDist L]
    [CompleteSpace L] [Field E] [Algebra L E] [FiniteDimensional L E] (μ : RingSeminorm E)
    (hμ1 : μ 1 = 1) (hna : IsNonarchimedean μ) (hsm : ∀ (c : L) (x : E), μ (c • x) = ‖c‖ * μ x) :
    (∀ x y : E, smoothingFun μ (x * y) = smoothingFun μ x * smoothingFun μ y) ∧
      (∀ x : E, smoothingFun μ x = 0 → x = 0) := by
  have : Algebra.IsAlgebraic L E := Algebra.IsAlgebraic.of_finite L E
  let f : AlgebraNorm L E :=
    { smoothingSeminorm μ hμ1.le hna with
      smul' := smoothingFun_smul μ hμ1 hsm
      eq_zero_of_map_eq_zero' := fun x hx => by
        by_contra hne
        exact smooth_ne_zero μ hμ1 hna hne hx }
  have hf : ∀ x, f x = smoothingFun μ x := fun _ => rfl
  have hpm : IsPowMul f := isPowMul_smoothingFun μ hμ1.le
  have hu := spectralNorm_unique hpm
  refine ⟨fun x y => ?_, fun x hx => ?_⟩
  · rw [← hf, ← hf, ← hf, hu]
    exact spectralAlgNorm_mul x y
  · by_contra hne
    exact smooth_ne_zero μ hμ1 hna hne hx

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm
