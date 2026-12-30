import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.EulerProductSize
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.GammaFactors.PolynomialFactorisation

open Filter Complex RamanujanSelberg GeneralLinearForms.B.euler GeneralLinearForms.SelbergMembership
open GeneralLinearForms.Proofs₂.GammaFactorReduction (ginv)

noncomputable section
namespace GeneralLinearForms.B.ratio

theorem ig_eq_prod_mul_ig_add_two (μ : Multiset ℂ) (s : ℂ) : ig μ s = (μ.map fun m => (s + m) / (2 * Real.pi)).prod * ig μ (s + 2) := by
  simp only [ig, ← Multiset.prod_map_mul, add_right_comm s 2, ← ginv]

theorem norm_prod {ι : Type} (μ : Multiset ι) (f : ι → ℂ) : ‖(μ.map f).prod‖ = (μ.map fun m => ‖f m‖).prod := by
  induction μ using Multiset.induction_on <;> simp [*]

theorem in_step {z : ℂ} (h : 1 ≤ z.re) : HasAbsLogNormLe 2 ((z + 2) / z) := by
  have a := h.trans (re_le_norm z)
  have b : 1 ≤ ‖z + 2‖ := le_trans (by simp; linarith) (re_le_norm _)
  have e := Real.add_one_le_exp 2
  have c := norm_add_le z 2
  have d := norm_sub_le (z + 2) 2
  rw [add_sub_cancel_right] at d
  rw [Complex.norm_two] at c d
  rw [HasAbsLogNormLe, norm_div, Set.mem_Icc, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith), div_le_iff₀ (by linarith)]
  constructor <;> nlinarith

end GeneralLinearForms.B.ratio
open GeneralLinearForms.B.ratio

theorem GeneralLinearForms.B.s_ratio : GeneralLinearForms.B.St_ratio := by
  rintro ⟨c, hc⟩
  refine ⟨c + c + (2 + 2) + |Real.log ‖(2 * Real.pi : ℂ)⁻¹‖|, fun A D t h => ?_⟩
  set s : ℂ := 2 + t * I with hs
  have re : s.re = 2 := by simp [hs]
  have L2 := HasAbsLogNormLe.iff.2 (hc A D s h (by linarith))
  have L4 := HasAbsLogNormLe.iff.2 (hc A D (s + 2) h (by simp; linarith))
  have R : HasAbsLogNormLe _ (A.T.map fun τ : ℝ => (s - τ * I + 2) / (s - τ * I) * ((s - 1 - τ * I + 2) / (s - 1 - τ * I))).prod :=
    HasAbsLogNormLe.prod (by norm_num) h.poles fun τ _ => (in_step (by simp [re])).mul (in_step (by simp [re]; norm_num))
  have G : HasAbsLogNormLe _ (A.μ.map fun _ => (2 * Real.pi : ℂ)⁻¹).prod := HasAbsLogNormLe.prod (abs_nonneg _) h.gamma.1.le fun _ _ => HasAbsLogNormLe.iff.2 ⟨by simp, le_rfl⟩
  have w := HasAbsLogNormLe.iff.1 (((L4.mul L2.inv).mul R).mul G)
  have n2 := (HasAbsLogNormLe.iff.1 L2).1
  have n4 := (HasAbsLogNormLe.iff.1 L4).1
  have Q : (A.Q : ℂ) ≠ 0 := ofReal_ne_zero.2 h.QPositive.ne'
  have eR : (A.T.map fun τ : ℝ => (s - τ * I + 2) / (s - τ * I) * ((s - 1 - τ * I + 2) / (s - 1 - τ * I))).prod =
      (A.T.map fun τ : ℝ => (s + 2 - τ * I) * (s + 2 - 1 - τ * I)).prod / (A.T.map fun τ : ℝ => (s - τ * I) * (s - 1 - τ * I)).prod := by
    rw [← Multiset.prod_map_div]; congr 2; ext τ; rw [div_mul_div_comm]; congr 2 <;> ring
  have eC : A.C t = ‖(A.Q : ℂ) ^ 2 * (A.μ.map (s + ·)).prod‖ := by simp [LFunctionData.C, norm_prod, hs]
  rw [eR] at w
  simp only [LFunctionData.L, ig_eq_prod_mul_ig_add_two A.μ s, cpow_add _ _ Q, cpow_two, div_eq_mul_inv (s + _), Multiset.prod_map_mul (f := (s + ·))] at w n2 n4
  simp only [ne_eq, div_eq_zero_iff, mul_eq_zero, not_or] at n2 n4
  obtain ⟨⟨a1, ⟨a2, a3⟩, a4⟩, a5, a6⟩ := n2
  obtain ⟨⟨b1, -⟩, -, b2⟩ := n4
  rw [eC, show 4 + t * I = s + 2 by rw [hs]; ring, ← Real.log_div (by simpa) (by simpa), ← norm_div, ← Real.log_div (by simp [a1, b1]) (by simp [h.QPositive.ne', a2]), ← norm_div]
  convert w.2 using 4
  · generalize (A.T.map fun τ : ℝ => (s - τ * I) * (s - 1 - τ * I)).prod = P, (A.T.map fun τ : ℝ => (s + 2 - τ * I) * (s + 2 - 1 - τ * I)).prod = P' at a6 b2 ⊢
    field_simp
  · ring
