import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.CurveStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.FormalExponential

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open PowerSeries

noncomputable section

variable {K : Type} [NontriviallyNormedField K]

section Exp

variable [CharZero K]

theorem ex1_eq (y : PowerSeries K) : ex1 y = AbsoluteGrothendieck.SenFunctionGaussPoints.U.S1.formalExp y := rfl

theorem ex1_add {y z : PowerSeries K} (hy : constantCoeff y = 0) (hz : constantCoeff z = 0) :
    ex1 (y + z) = ex1 y * ex1 z :=
  AbsoluteGrothendieck.SenFunctionGaussPoints.U.Ty.cleanQuotient_lemma3 hy hz

theorem ex1_zero₂ : ex1 (0 : PowerSeries K) = 1 :=
  AbsoluteGrothendieck.SenFunctionGaussPoints.U.Ty.cleanQuotient_lemma8

theorem ex1_const {y : PowerSeries K} (hy : constantCoeff y = 0) :
    constantCoeff (ex1 y) = 1 :=
  AbsoluteGrothendieck.SenFunctionGaussPoints.U.Ty.cleanQuotient_lemma4 hy

theorem ex1_nsmul {y : PowerSeries K} (hy : constantCoeff y = 0) (n : ℕ) :
    ex1 (n • y) = ex1 y ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero, ex1_zero₂]
  | succ n ih =>
    have hn : constantCoeff (n • y) = 0 := by rw [map_nsmul, hy, smul_zero]
    rw [succ_nsmul, ex1_add hn hy, ih, pow_succ]

theorem ex1_subst {y a : PowerSeries K} (ha : HasSubst a) (hy : constantCoeff y = 0) :
    ex1 (y.subst a) = (ex1 y).subst a :=
  (subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hy) ha _).symm

theorem ex1_X : ex1 (X : PowerSeries K) = exp K := X_subst _

theorem ex1_rescale {y : PowerSeries K} (hy : constantCoeff y = 0) (c : K) :
    ex1 (rescale c y) = rescale c (ex1 y) := by
  rw [rescale_eq_subst, rescale_eq_subst]
  exact ex1_subst (HasSubst.smul_X' c) hy

theorem formalExp_C_mul_X_eq_rescale_exp (c : K) : ex1 (C c * X) = rescale c (exp K) := by
  rw [← rescale_X, ex1_rescale (by simp), ex1_X]

end Exp

section Int

variable [IsUltrametricDist K]

theorem intP_one₂ : HasIntegralCoeffs₄ (1 : PowerSeries K) := by
  intro m
  rw [coeff_one]
  split_ifs <;> simp

theorem hasIntegralCoeffs₄_C {c : K} (hc : ‖c‖ ≤ 1) : HasIntegralCoeffs₄ (C c) := by
  intro m
  rw [coeff_C]
  split_ifs
  · exact hc
  · simp

theorem hasIntegralCoeffs₄_add {f g : PowerSeries K} (hf : HasIntegralCoeffs₄ f) (hg : HasIntegralCoeffs₄ g) : HasIntegralCoeffs₄ (f + g) :=
  fun m => by
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf m) (hg m))

theorem hasIntegralCoeffs₄_neg {f : PowerSeries K} (hf : HasIntegralCoeffs₄ f) : HasIntegralCoeffs₄ (-f) :=
  fun m => by rw [map_neg, norm_neg]; exact hf m

theorem hasIntegralCoeffs₄_sub {f g : PowerSeries K} (hf : HasIntegralCoeffs₄ f) (hg : HasIntegralCoeffs₄ g) : HasIntegralCoeffs₄ (f - g) := by
  rw [sub_eq_add_neg]; exact hasIntegralCoeffs₄_add hf (hasIntegralCoeffs₄_neg hg)

theorem intP_mul₂ {f g : PowerSeries K} (hf : HasIntegralCoeffs₄ f) (hg : HasIntegralCoeffs₄ g) : HasIntegralCoeffs₄ (f * g) :=
  fun m => by
    rw [coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_
    rw [norm_mul]
    exact mul_le_one₀ (hf _) (norm_nonneg _) (hg _)

theorem hasIntegralCoeffs₄_pow {f : PowerSeries K} (hf : HasIntegralCoeffs₄ f) (n : ℕ) : HasIntegralCoeffs₄ (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact intP_one₂
  | succ n ih => rw [pow_succ]; exact intP_mul₂ ih hf

theorem hasIntegralCoeffs₄_rescale {f : PowerSeries K} (hf : HasIntegralCoeffs₄ f) {c : K} (hc : ‖c‖ ≤ 1) :
    HasIntegralCoeffs₄ (rescale c f) := fun m => by
  rw [coeff_rescale, norm_mul, norm_pow]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hc) (norm_nonneg _) (hf m)

theorem hasIntegralCoeffs₄_subst_X_pow {f : PowerSeries K} (hf : HasIntegralCoeffs₄ f) {k : ℕ} (hk : k ≠ 0) :
    HasIntegralCoeffs₄ (f.subst (X ^ k : PowerSeries K)) := fun m => by
  rw [coeff_subst_X_pow hk]
  split_ifs
  · simpa using hf _
  · simp

end Int

end

end AbsoluteGrothendieck.TiltCurvesLeaf
