import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.OscillatoryIntegrals.JointIntegrand

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.OscillatoryIntegralSmoothness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.GodementJacquet.ConvolutionRealPlace (un toUnit_val_of_isUnit continuousOn_toUnit isOpen_U ent_le exists_one_le_entryBound₂ smooth_zero_function wd_cons wd_smul smooth_smul_function smooth_wordDeriv_forall cont_wd)

variable {n l : ℕ}

theorem UB_wd_of_length_le {r N M : ℕ} {B : ℝ} {Φ : GL (Fin n) ℝ → ℂ} (h : HasDerivativeGrowthBound r (N + M) B Φ) {w : List (Fin n × Fin n)}
    (hw : w.length ≤ N) : HasDerivativeGrowthBound r M B (wd w Φ) := by
  intro w' hw' g C hC hg
  rw [← wd_append]
  exact h (w' ++ w) (by rw [List.length_append]; omega) g C hC hg

def rho (l : ℕ) (x : Fin l → ℝ) : ℝ := (1 + ‖x‖) ^ (-((l : ℝ) + 1))

theorem rho_int : Integrable (rho l) volume := by
  have := integrable_one_add_norm (E := Fin l → ℝ) (μ := volume) (r := (l : ℝ) + 1) (by simp)
  exact this

theorem dec {a K : ℝ} {r : ℕ} (x : Fin l → ℝ) (h : a * (1 + ‖x‖) ^ (r + l + 1) ≤ K * (1 + ‖x‖) ^ r) :
    a ≤ K * rho l x := by
  have ht : 0 < 1 + ‖x‖ := by positivity
  have hr : rho l x = ((1 + ‖x‖) ^ (l + 1))⁻¹ := by
    rw [rho, Real.rpow_neg ht.le, show ((l : ℝ) + 1) = ((l + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [hr, le_mul_inv_iff₀ (by positivity)]
  have e : (1 + ‖x‖) ^ (r + l + 1) = (1 + ‖x‖) ^ (l + 1) * (1 + ‖x‖) ^ r := by
    rw [← pow_add]; congr 1; omega
  rw [e, ← mul_assoc] at h
  exact le_of_mul_le_mul_right h (by positivity)

theorem exists_norm_inn_le_mul_rho (hos1 : InnerIntegralDecay) {r : ℕ} (hl0 : 0 < l) (hln : l < n) {F : (Fin l → ℝ) → ℂ} (hF : Bump l F) :
    ∃ A : ℝ, ∀ (Φ : GL (Fin n) ℝ → ℂ) B, IsSmoothOnRealGroup Φ → HasDerivativeGrowthBound r (r + l + 1) B Φ → ∀ x g (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C g →
      ‖inn l F Φ x x g‖ ≤ A * B * C ^ (r + 2 * (r + l + 1)) * rho l x := by
  obtain ⟨A, hA⟩ := hos1 n l r (r + l + 1) F hl0 hln hF
  exact ⟨A, fun Φ B hΦ hB x g C hC hg => dec x (hA Φ B hΦ hB x x g C hC hg)⟩

theorem osc_derivUnderIntegral (h1 : ConverseTheoremPreliminaries.St_r1) (hdui : DifferentiationUnderIntegralGL) (hos1 : InnerIntegralDecay) (hl0 : 0 < l) (hln : l < n) {F : (Fin l → ℝ) → ℂ}
    (hF : Bump l F) {r : ℕ} {Φ : GL (Fin n) ℝ → ℂ} (hΦ : HasUniformModerateGrowth₂ r Φ) :
    IsSmoothOnRealGroup (osc l F Φ) ∧ ∀ w g, wd w (osc l F Φ) g = osc l F (wd w Φ) g := by
  have hosc : osc l F Φ = fun g => ∫ x, inn l F Φ x x g := rfl
  have hw : ∀ w g, (fun x => wd w (inn l F Φ x x) g) = fun x => inn l F (wd w Φ) x x g :=
    fun w g => funext fun x => (inn_derivUnderIntegral h1 hdui hln hF hΦ x x).2 w g
  obtain ⟨A, hA⟩ := exists_norm_inn_le_mul_rho hos1 (r := r) hl0 hln hF
  have key := hdui n (Fin l → ℝ) volume (fun x => inn l F Φ x x) (fun x => (inn_derivUnderIntegral h1 hdui hln hF hΦ x x).1)
    (fun w g => by rw [hw]; exact (stronglyMeasurable_inn_diag hln hF (cont_wd h1 hΦ.1 w) g).aestronglyMeasurable)
    (fun w C => by
      obtain ⟨B, hB⟩ := hΦ.2 (w.length + (r + l + 1))
      refine ⟨fun x => A * B * max C 1 ^ (r + 2 * (r + l + 1)) * rho l x, rho_int.const_mul _, fun x g hg => ?_⟩
      have := congrFun (hw w g) x
      rw [this]
      exact hA _ B (smooth_wordDeriv_forall h1 hΦ.1 w) (UB_wd_of_length_le hB le_rfl) x g _ (le_max_right _ _) (bn_real_of_le hg (le_max_left _ _)))
  rw [hosc]
  exact ⟨key.1, fun w g => by rw [key.2]; exact congrArg (fun u => ∫ x, u x) (hw w g)⟩

end GeneralLinearForms.GodementJacquet.OscillatoryIntegralSmoothness
