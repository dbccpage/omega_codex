import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.WhittakerFunctional.LastRow

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.WhittakerColumnInduction₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {n : ℕ}

theorem supp (hm : St_mat) (hr1 : St_r1) (l : ℕ) (hl : l < n) (c : ℕ → ℕ × ℂ) (T : (GL (Fin n) ℝ → ℂ) → GL (Fin n) ℝ → ℂ)
    (I : Inv (SmoothRealPrincipalSeries n c) (l + 1) T) (f : GL (Fin n) ℝ → ℂ) (hf : f ∈ SmoothRealPrincipalSeries n c) (hc : HasBoundedCellSupport l f) :
    ∃ R : ℝ, ∀ x : Fin l → ℝ, R < ‖x‖ → T f (col l x) = 0 := by
  obtain ⟨R, hR⟩ := hc
  refine ⟨R, fun x hx => ?_⟩
  rw [T_at I]
  refine I.zero _ (comp_mul_right_mem_smoothRealPrincipalSeries hr1 c f hf _) (fun z hz => ?_)
  by_contra hne
  have hb := hR (z * col l x) (zs_mul_col hm l z hz x) (by simpa [mul_assoc] using hne)
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hb ⟨0, by omega⟩ ⟨0, by omega⟩).1
  have : ‖x‖ ≤ R := by
    refine (pi_norm_le_iff_of_nonneg hR0).mpr (fun a => ?_)
    have ha : (Fin.castLE hl.le a).val < l := by simp
    have e := mul_col_apply_of_zs l hl z hz x (Fin.castLE hl.le a) ha
    have : (⟨(Fin.castLE hl.le a).val, ha⟩ : Fin l) = a := Fin.ext (by simp)
    rw [this] at e
    rw [← e]; exact (hb _ _).1
  linarith

theorem col_up (hm : St_mat) (l : ℕ) (h : l ≤ n) (d : GL (Fin l) ℝ) (x : Fin l → ℝ) :
    (col l x : GL (Fin n) ℝ) * up h d = up h d * col l ((d⁻¹ : GL (Fin l) ℝ).val *ᵥ x) := by
  have e := ((hm ℝ n).cj l h d⁻¹ x).1
  rw [map_inv] at e
  calc (col l x : GL (Fin n) ℝ) * up h d = up h d * ((up h d)⁻¹ * col l x) * up h d := by group
    _ = up h d * (col l ((d⁻¹ : GL (Fin l) ℝ).val *ᵥ x) * (up h d)⁻¹) * up h d := by rw [e]
    _ = _ := by group

theorem low_col (hm : St_mat) (hr1 : St_r1) (l : ℕ) (c : ℕ → ℕ × ℂ) (T : (GL (Fin n) ℝ → ℂ) → GL (Fin n) ℝ → ℂ)
    (I : Inv (SmoothRealPrincipalSeries n c) (l + 1) T) (ω : GL (Fin n) ℝ → ℂ)
    (hω : ∀ f ∈ SmoothRealPrincipalSeries n c, HasBoundedCellSupport (l + 1) f → ∀ γ, Low (l + 1 - 1) γ → T f γ = ω γ * T f 1)
    (f : GL (Fin n) ℝ → ℂ) (hf : f ∈ SmoothRealPrincipalSeries n c) (hc : HasBoundedCellSupport l f) (δ : GL (Fin n) ℝ) (hδ : Low l δ) (y : Fin l → ℝ) :
    T f (δ * col l y) = ω δ * T f (col l y) := by
  rw [← I.rt f (col l y) δ, hω _ (comp_mul_right_mem_smoothRealPrincipalSeries hr1 c f hf _) (cl_col hm l f hc y) δ (by simpa using hδ), I.rt, one_mul]

variable (L : Fin n) {l : ℕ} (hL : L.val + 1 = l) (p0 : Fin l) (hp : p0.val + 1 = l) (hln : l ≤ n)
include hL hp

theorem Low_gam_inv_mul (hm : St_mat) (ξ : Fin l → ℝ) (h0 : ξ p0 ≠ 0) (γ : GL (Fin n) ℝ) (hγ : Low (l - 1) γ) :
    Low l ((gam n l ξ)⁻¹ * γ) :=
  low_mul hm l _ _ (low_inv hm l _ (gam_low L hL p0 hp ξ h0)) (low_mono (l - 1) l (by omega) γ hγ)

theorem pt (hm : St_mat) (hr1 : St_r1) (c : ℕ → ℕ × ℂ) (T : (GL (Fin n) ℝ → ℂ) → GL (Fin n) ℝ → ℂ)
    (I : Inv (SmoothRealPrincipalSeries n c) (l + 1) T) (ω : GL (Fin n) ℝ → ℂ)
    (hω : ∀ f ∈ SmoothRealPrincipalSeries n c, HasBoundedCellSupport (l + 1) f → ∀ γ, Low (l + 1 - 1) γ → T f γ = ω γ * T f 1)
    (f : GL (Fin n) ℝ → ℂ) (hf : f ∈ SmoothRealPrincipalSeries n c) (hc : HasBoundedCellSupport l f) (ξ : Fin l → ℝ) (h0 : ξ p0 ≠ 0)
    (γ : GL (Fin n) ℝ) (hγ : Low (l - 1) γ) (x : Fin l → ℝ) :
    T f (col l x * (gam n l ξ)⁻¹ * γ) =
      ω ((gam n l ξ)⁻¹ * γ) * T f (col l ((bk l hln ((gam n l ξ)⁻¹ * γ))⁻¹ *ᵥ x)) := by
  have hδ := Low_gam_inv_mul L hL p0 hp hm ξ h0 γ hγ
  obtain ⟨d, hd, hdv⟩ := exists_up_eq_and_val_eq_bk hm l hln _ hδ
  have hdi : (d⁻¹ : GL (Fin l) ℝ).val = (bk l hln ((gam n l ξ)⁻¹ * γ))⁻¹ := by
    rw [Matrix.coe_units_inv, hdv]
  rw [mul_assoc, ← hd, col_up hm l hln d x, hd, low_col hm hr1 l c T I ω hω f hf hc _ hδ, hdi]

end
end GeneralLinearForms.GodementJacquet.WhittakerColumnInduction₂
