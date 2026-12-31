import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.GrowthBounds.FinitePlacesProduct

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.TotallyRealInfiniteNorms
open GeneralLinearForms.Proofs₂
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section
variable {k : Type} [Field k] [NumberField k]

theorem zero_le_KM (M : (Ad k)ˣ) (R : ℕ) : 0 ≤ IdeleDenominatorConstant M R :=
  finprod_nonneg fun _ => pow_nonneg (le_max_of_le_right zero_le_one) _

theorem norm_adeleRealComponent_pos [IsTotallyReal k] (β : (Ad k)ˣ) (τ : k →+* ℂ) : 0 < ‖grA τ β.val‖ :=
  norm_pos_iff.2 (β.isUnit.map (grA τ)).ne_zero

theorem real_le [IsTotallyReal k] (β : (Ad k)ˣ) (R N : ℕ) :
    ∏ τ : k →+* ℂ, mx ‖grA τ β.val‖ ^ R * ((1 + ‖grA τ β.val‖) ^ (N + 2 * R))⁻¹ ≤
      ((∏ τ : k →+* ℂ, ‖grA τ β.val‖) ^ R)⁻¹ * ((1 + ‖pinf β.val‖) ^ N)⁻¹ := by
  calc ∏ τ : k →+* ℂ, mx ‖grA τ β.val‖ ^ R * ((1 + ‖grA τ β.val‖) ^ (N + 2 * R))⁻¹
      ≤ ∏ τ : k →+* ℂ, (‖grA τ β.val‖ ^ R)⁻¹ * ((1 + ‖grA τ β.val‖) ^ N)⁻¹ :=
        Finset.prod_le_prod₀ (fun τ _ => mul_nonneg (pow_nonneg (maxInv_nonneg (norm_adeleRealComponent_pos β τ)) _) (by positivity))
          fun τ _ => real_pt (norm_adeleRealComponent_pos β τ) R N
    _ = ((∏ τ : k →+* ℂ, ‖grA τ β.val‖) ^ R)⁻¹ * ((∏ τ : k →+* ℂ, (1 + ‖grA τ β.val‖)) ^ N)⁻¹ := by
        rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_inv_distrib, Finset.prod_pow, Finset.prod_pow]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (one_add_le _) N)) ?_
        have : 0 < ∏ τ : k →+* ℂ, ‖grA τ β.val‖ := Finset.prod_pos fun τ _ => norm_adeleRealComponent_pos β τ
        positivity

theorem step_i [IsTotallyReal k] (hb : AdeleComponentProperties k) (β M : (Ad k)ˣ) (hI : IsIntegralAdele₂ (M.val * β.val)) (R N : ℕ) :
    (∏ τ : k →+* ℂ, mx ‖grA τ β.val‖ ^ R * ((1 + ‖grA τ β.val‖) ^ (N + 2 * R))⁻¹) * ∏ᶠ v : Pl k, mx ‖pv v β.val‖ ^ R ≤
      IdeleDenominatorConstant M R * (gz N M β.val * Real.exp (-(R : ℝ) * ln β)) := by
  have h1 := real_le β R N
  have h2 := fin_le hb β M hI R
  have hP : 0 < ∏ τ : k →+* ℂ, ‖grA τ β.val‖ := Finset.prod_pos fun τ _ => norm_adeleRealComponent_pos β τ
  have hF : 0 < ∏ᶠ v : Pl k, ‖pv v β.val‖ := GeneralLinearForms.Proofs₂.IdeleLogNorm.fp_pos hb β
  have hK := zero_le_KM M R
  have hgz : gz N M β.val = ((1 + ‖pinf β.val‖) ^ N)⁻¹ := by unfold gz; rw [if_pos hI]
  rw [hgz, neg_mul, Real.exp_neg, Real.exp_nat_mul, exp_ideleLogNorm_eq_prod hb]
  calc (∏ τ : k →+* ℂ, mx ‖grA τ β.val‖ ^ R * ((1 + ‖grA τ β.val‖) ^ (N + 2 * R))⁻¹) * ∏ᶠ v : Pl k, mx ‖pv v β.val‖ ^ R
      ≤ (((∏ τ : k →+* ℂ, ‖grA τ β.val‖) ^ R)⁻¹ * ((1 + ‖pinf β.val‖) ^ N)⁻¹) *
          (((∏ᶠ v : Pl k, ‖pv v β.val‖) ^ R)⁻¹ * IdeleDenominatorConstant M R) :=
        mul_le_mul h1 h2 (finprod_nonneg fun v => pow_nonneg (maxInv_nonneg (GeneralLinearForms.Proofs₂.IdeleLogNorm.norm_localPart_idele_pos β v)) _) (by positivity)
    _ = _ := by rw [mul_pow, mul_inv]; ring
end

end GeneralLinearForms.GodementJacquet.TotallyRealInfiniteNorms
