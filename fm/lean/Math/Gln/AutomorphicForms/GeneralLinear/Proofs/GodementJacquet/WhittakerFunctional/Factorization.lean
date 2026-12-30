import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.WhittakerFunctional.LinearChangeOfVariables

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.WhittakerColumnInduction₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates (rowReplacedIdentity₂ inverseRowEntry e0 NonzeroCoordinateSet isOpen_nonzeroCoordinateSet)

section
variable {n l : ℕ}

theorem ent_bd (γ : GL (Fin n) ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a b, ‖γ.val a b‖ ≤ C :=
  ⟨∑ a, ∑ b, ‖γ.val a b‖, by positivity, fun a b =>
    (Finset.single_le_sum (f := fun b => ‖γ.val a b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, ‖γ.val a b‖) (fun _ _ => by positivity) (Finset.mem_univ a))⟩

variable (L : Fin n) (hL : L.val + 1 = l) (p0 : Fin l) (hp : p0.val + 1 = l) (hln : l ≤ n)
include hL hp

theorem gam_ent (ξ : Fin l → ℝ) (hξ : ‖ξ - e0 l‖ ≤ 1 / 2) (γ : GL (Fin n) ℝ) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ a b, ‖γ.val a b‖ ≤ C) (a b : Fin l) : ‖bk l hln ((gam n l ξ)⁻¹ * γ) a b‖ ≤ n * (3 * C) := by
  have h0 : ξ p0 ≠ 0 := (lt_of_lt_of_le (by norm_num) (GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates.box p0 hp ξ hξ).1).ne'
  simp only [bk, of_apply, Units.val_mul]
  rw [GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates.gam_inv L hL p0 hp ξ h0]
  exact GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates.norm_mul_apply_le_of_norm_apply_le _ _ 3 C (by norm_num)
    (GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates.norm_rowReplacedIdentity_apply_le _ (GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates.abs_inverseRowEntry_le_three p0 hp ξ hξ)) hC _ _

include hln in
theorem kf (hlt : l < n) (hm : St_mat) (hr1 : St_r1) (c : ℕ → ℕ × ℂ) (T : (GL (Fin n) ℝ → ℂ) → GL (Fin n) ℝ → ℂ)
    (hI : Inv (SmoothRealPrincipalSeries n c) (l + 1) T) (ω : GL (Fin n) ℝ → ℂ)
    (hω : ∀ f ∈ SmoothRealPrincipalSeries n c, HasBoundedCellSupport (l + 1) f → ∀ γ, Low (l + 1 - 1) γ → T f γ = ω γ * T f 1)
    (f : GL (Fin n) ℝ → ℂ) (hf : f ∈ SmoothRealPrincipalSeries n c) (hc : HasBoundedCellSupport l f) (hT : Continuous (T f))
    (F : (Fin l → ℝ) → ℂ) (hF : Bump l F) (γ : GL (Fin n) ℝ) (hγ : Low (l - 1) γ) :
    osc l F (T f) γ = (∫ ξ, F ξ * ω ((gam n l ξ)⁻¹ * γ) * ((|((gam n l ξ)⁻¹ * γ).val.det| : ℝ) : ℂ)) *
      ∫ y, exp (-(2 * Real.pi * I * (lastEntry y : ℝ))) * T f (col l y) := by
  obtain ⟨H, hH⟩ : ∃ H : (Fin l → ℝ) × (Fin l → ℝ) → ℂ, H = fun p =>
      F p.2 * exp (-(2 * Real.pi * I * (p.2 ⬝ᵥ p.1 : ℝ))) * T f (col l p.1 * (gam n l p.2)⁻¹ * γ) := ⟨_, rfl⟩
  have hHc : Continuous H := by rw [hH]; exact H_cont L hL p0 hp F hF (T f) hT γ
  obtain ⟨R, hR⟩ := supp hm hr1 l hlt c T hI f hf hc
  obtain ⟨C, hC0, hC⟩ := ent_bd γ
  have hsupp : ∀ ξ, F ξ ≠ 0 → ‖ξ - e0 l‖ ≤ 1 / 2 ∧ ξ p0 ≠ 0 := fun ξ hF0 =>
    ⟨hF.2 ξ hF0, (lt_of_lt_of_le (by norm_num) (GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates.box p0 hp ξ (hF.2 ξ hF0)).1).ne'⟩
  have hHs : HasCompactSupport H := by
    refine HasCompactSupport.intro ((isCompact_closedBall (0 : Fin l → ℝ) (l * (n * (3 * C)) * max R 0)).prod
      (isCompact_closedBall (e0 l) (1 / 2))) ?_
    intro p hp'
    by_contra hne
    apply hp'
    rw [hH] at hne
    have hF0 : F p.2 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
    obtain ⟨hξ, h0⟩ := hsupp p.2 hF0
    have hT0 : T f (col l p.1 * (gam n l p.2)⁻¹ * γ) ≠ 0 := right_ne_zero_of_mul hne
    rw [pt L hL p0 hp hln hm hr1 c T hI ω hω f hf hc p.2 h0 γ hγ p.1] at hT0
    have hu := right_ne_zero_of_mul hT0
    have hy : ‖(bk l hln ((gam n l p.2)⁻¹ * γ))⁻¹ *ᵥ p.1‖ ≤ max R 0 := by
      by_contra hlt; push Not at hlt; exact hu (hR _ (lt_of_le_of_lt (le_max_left _ _) hlt))
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      obtain ⟨d, _, hdv⟩ := exists_up_eq_and_val_eq_bk hm l hln _ (Low_gam_inv_mul L hL p0 hp hm p.2 h0 γ hγ)
      have e : p.1 = bk l hln ((gam n l p.2)⁻¹ * γ) *ᵥ ((bk l hln ((gam n l p.2)⁻¹ * γ))⁻¹ *ᵥ p.1) := by
        rw [mulVec_mulVec, ← hdv, ← Matrix.coe_units_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
      rw [e]
      refine (mulVec_le _ _ (by positivity) (gam_ent L hL p0 hp hln p.2 hξ γ C hC0 hC) _).trans ?_
      exact mul_le_mul_of_nonneg_left hy (by positivity)
    · rw [Metric.mem_closedBall, dist_eq_norm]; exact hξ
  have hHi : Integrable H (volume.prod volume) := hHc.integrable_of_hasCompactSupport hHs
  have hosc : osc l F (T f) γ = ∫ x, ∫ ξ, H (x, ξ) := by rw [hH]; rfl
  rw [hosc, integral_integral_swap (f := fun x ξ => H (x, ξ)) hHi]
  have hin : ∀ ξ, ∫ x, H (x, ξ) = F ξ * ω ((gam n l ξ)⁻¹ * γ) * ((|((gam n l ξ)⁻¹ * γ).val.det| : ℝ) : ℂ) *
      ∫ y, exp (-(2 * Real.pi * I * (lastEntry y : ℝ))) * T f (col l y) := by
    intro ξ
    by_cases hF0 : F ξ = 0
    · simp [hH, hF0]
    obtain ⟨hξ, h0⟩ := hsupp ξ hF0
    obtain ⟨d, hd, hdv⟩ := exists_up_eq_and_val_eq_bk hm l hln _ (Low_gam_inv_mul L hL p0 hp hm ξ h0 γ hγ)
    have hdi : (bk l hln ((gam n l ξ)⁻¹ * γ))⁻¹ = (d⁻¹ : GL (Fin l) ℝ).val := by
      rw [Matrix.coe_units_inv, hdv]
    obtain ⟨g, hg⟩ : ∃ g : (Fin l → ℝ) → ℂ, g = fun z => exp (-(2 * Real.pi * I * (ξ ⬝ᵥ (d.val *ᵥ z) : ℝ))) * T f (col l z) :=
      ⟨_, rfl⟩
    have e1 : ∀ x, H (x, ξ) = F ξ * ω ((gam n l ξ)⁻¹ * γ) * g ((d⁻¹ : GL (Fin l) ℝ).val *ᵥ x) := by
      intro x
      have hx : d.val *ᵥ ((d⁻¹ : GL (Fin l) ℝ).val *ᵥ x) = x := by
        rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
      rw [hH]
      simp only
      rw [pt L hL p0 hp hln hm hr1 c T hI ω hω f hf hc ξ h0 γ hγ x, hdi, hg]
      simp only
      rw [hx]
      ring
    rw [integral_congr_ae (Eventually.of_forall e1), integral_const_mul, cv d⁻¹ g]
    have hdet : (d⁻¹ : GL (Fin l) ℝ).val.det = (((gam n l ξ)⁻¹ * γ).val.det)⁻¹ := by
      rw [Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      congr 1
      have := ((hm ℝ n).up l hln d).1
      rw [hd] at this
      have e2 := congrArg (fun u : ℝˣ => (u : ℝ)) this
      simp only [Matrix.GeneralLinearGroup.val_det_apply] at e2
      exact e2.symm
    have hJ : g = fun y => exp (-(2 * Real.pi * I * (lastEntry y : ℝ))) * T f (col l y) := by
      rw [hg]; funext z; rw [hdv, dotProduct_bk_mulVec_eq_lst L hL p0 hp hln ξ h0 γ hγ z]
    rw [hJ, hdet, abs_inv, inv_inv]
    ring
  simp_rw [hin]
  rw [integral_mul_const]

end
end GeneralLinearForms.GodementJacquet.WhittakerColumnInduction₂
