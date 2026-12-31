import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.WhittakerFunctional.Factorization
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.LongWeylElement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.WhittakerColumnInduction₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates (rowReplacedIdentity₂ inverseRowEntry e0 NonzeroCoordinateSet isOpen_nonzeroCoordinateSet)

section
variable {n l : ℕ}

theorem exists_apply_wl_mul_lowerTriangular_eq_mul (hwl : InverseTransposeLongWeylRules) (c : ℕ → ℕ × ℂ) (f : GL (Fin n) ℝ → ℂ) (hf : f ∈ SmoothRealPrincipalSeries n c) (δ : GL (Fin n) ℝ) (hδ : IsLowerTriangular₂ δ) :
    ∃ k : ℂ, ∀ h, f (wl n * δ * h) = k * f (wl n * h) := by
  have hww : (wl n : GL (Fin n) ℝ) * wl n = 1 := (hwl ℝ n).2.2.1
  obtain ⟨b, hb⟩ : ∃ b : GL (Fin n) ℝ, b = wl n * δ * wl n := ⟨_, rfl⟩
  have hbe : ∀ a c, b.val a c = δ.val (Fin.rev a) (Fin.rev c) := fun a c => by
    rw [hb]; exact GeneralLinearForms.Proofs₂.LongWeylElement.conj_apply δ a c
  have hup : ∀ a c : Fin n, c < a → b.val a c = 0 := fun a c h => by
    rw [hbe]; exact hδ _ _ (Fin.rev_lt_rev.mpr h)
  have hdet : δ.val.det = ∏ i, δ.val i i := Matrix.det_of_isLowerTriangular _ ((lt_iff δ).mp hδ)
  have hdet0 : δ.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp δ.isUnit).ne_zero
  have hdiag : ∀ i, b.val i i ≠ 0 := by
    intro i; rw [hbe]; intro h0; apply hdet0; rw [hdet]; exact Finset.prod_eq_zero (Finset.mem_univ _) h0
  let t : Fin n → ℝˣ := fun i => Units.mk0 (b.val i i) (hdiag i)
  have hy : Uni (b * (dg t)⁻¹) := by
    intro a c hca
    have e : (b * (dg t)⁻¹).val a c = b.val a c * (b.val c c)⁻¹ := by
      rw [Units.val_mul]
      show (b.val * diagonal (fun i => (((t i)⁻¹ : ℝˣ) : ℝ))) a c = _
      rw [mul_diagonal]; simp [t]
    rw [e]
    rcases lt_or_eq_of_le hca with h | h
    · rw [hup a c h, zero_mul, if_neg (ne_of_gt h)]
    · subst h; rw [if_pos rfl, mul_inv_cancel₀ (hdiag _)]
  refine ⟨∏ i : Fin n, realQuasiCharacter₂ (c i) (t i) * ((‖((t i : ℝˣ) : ℝ)‖ ^ (((n : ℝ) - 1) / 2 - i.val) : ℝ) : ℂ), fun h => ?_⟩
  have e1 : (wl n : GL (Fin n) ℝ) * δ * h = (b * (dg t)⁻¹) * dg t * (wl n * h) := by
    rw [inv_mul_cancel_right, hb, mul_assoc (wl n * δ) (wl n) (wl n * h), ← mul_assoc (wl n) (wl n) h, hww, one_mul]
  rw [e1]
  exact hf.1 _ _ _ hy

variable (L : Fin n) (hL : L.val + 1 = l) (p0 : Fin l) (hp : p0.val + 1 = l) (hln : l ≤ n)
include hL hp hln

theorem zero_f (hm : St_mat) (hwl : InverseTransposeLongWeylRules) (hr1 : St_r1) (c : ℕ → ℕ × ℂ) (T : (GL (Fin n) ℝ → ℂ) → GL (Fin n) ℝ → ℂ)
    (hI : Inv (SmoothRealPrincipalSeries n c) (l + 1) T) (f : GL (Fin n) ℝ → ℂ) (hf : f ∈ SmoothRealPrincipalSeries n c) (hz : ∀ z, IsUnipotentTrivialColumns₂ l z → f (wl n * z) = 0)
    (F : (Fin l → ℝ) → ℂ) (hF : Bump l F) : osc l F (T f) 1 = 0 := by
  have key : ∀ x ξ : Fin l → ℝ, F ξ ≠ 0 → T f (RankinSelbergDefinitions.col l x * (gam n l ξ)⁻¹ * 1) = 0 := by
    intro x ξ hF0
    have hξ := hF.2 ξ hF0
    have h0 : ξ p0 ≠ 0 := (lt_of_lt_of_le (by norm_num) (GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates.box p0 hp ξ hξ).1).ne'
    have hδ := Low_gam_inv_mul L hL p0 hp hm ξ h0 1 (low_one _)
    obtain ⟨d, hd, -⟩ := exists_up_eq_and_val_eq_bk hm l hln _ hδ
    obtain ⟨δ, hδd⟩ : ∃ δ, δ = (gam n l ξ)⁻¹ * 1 := ⟨_, rfl⟩
    rw [← hδd] at hδ hd
    rw [mul_assoc, ← hδd, ← hd, col_up hm l hln d x, hd]
    obtain ⟨y, -⟩ : ∃ y, y = (d⁻¹ : GL (Fin l) ℝ).val *ᵥ x := ⟨_, rfl⟩
    rw [← hI.rt f _ δ, T_at hI]
    refine hI.zero _ (comp_mul_right_mem_smoothRealPrincipalSeries hr1 c _ (comp_mul_right_mem_smoothRealPrincipalSeries hr1 c f hf _) _) (fun z hz' => ?_)
    show f (wl n * z * δ * RankinSelbergDefinitions.col l _) = 0
    have hq : IsUnipotentFromRow l δ := ((low_iff l δ).mp hδ).1
    have hz2 : IsUnipotentTrivialColumns₂ (l + 1) (δ⁻¹ * z * δ) := ((hm ℝ n).nor l (l + 1) δ z (by omega) hq hz').1
    obtain ⟨k, hk⟩ := exists_apply_wl_mul_lowerTriangular_eq_mul hwl c f hf δ ((low_iff l δ).mp hδ).2
    have e : ∀ w : GL (Fin n) ℝ, (wl n : GL (Fin n) ℝ) * z * δ * w = wl n * δ * ((δ⁻¹ * z * δ) * w) := fun w => by group
    rw [e, hk, hz _ (zs_mul_col hm l _ hz2 _), mul_zero]
  unfold osc inn
  have h1 : ∀ x, (fun ξ => F ξ * exp (-(2 * Real.pi * I * (ξ ⬝ᵥ x : ℝ))) * T f (col l x * (gam n l ξ)⁻¹ * 1)) =
      fun _ => 0 := by
    intro x; funext ξ
    by_cases hF0 : F ξ = 0
    · simp [hF0]
    · rw [key x ξ hF0, mul_zero]
  simp_rw [h1]; simp

end
end GeneralLinearForms.GodementJacquet.WhittakerColumnInduction₂
