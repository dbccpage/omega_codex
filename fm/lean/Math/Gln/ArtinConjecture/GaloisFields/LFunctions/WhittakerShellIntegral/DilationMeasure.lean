import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.ShellFunction
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.SphericalIndicator
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical ENNReal NNReal Pointwise
noncomputable section
namespace ArtinGaloisProofs.ShellIntegralChangeOfVariables
variable {x : LF}

section gen
variable {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] [LocallyCompactSpace A] [ContinuousConstSMul G A] [MeasurableSpace A] [BorelSpace A]

theorem map_smul_gen (μ : Measure A) [μ.IsAddHaarMeasure] [μ.Regular] (u : G) :
    μ.map (fun y => u • y) = ((distribHaarChar A u)⁻¹ : ℝ≥0) • μ := by
  ext s hs
  rw [Measure.map_apply (measurable_const_smul u) hs, Set.preimage_smul, ← distribHaarChar_mul μ u⁻¹ s,
    map_inv, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]

theorem int_smul_gen (μ : Measure A) [μ.IsAddHaarMeasure] [μ.Regular] (u : G) (g : A → ℂ) :
    ∫ y, g y ∂μ = ((distribHaarChar A u : ℝ) : ℂ) * ∫ y, g (u • y) ∂μ := by
  have e := integral_map_equiv (μ := μ) (MeasurableEquiv.smul u) g
  simp only [MeasurableEquiv.smul_apply] at e
  rw [← e, map_smul_gen, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul, ← mul_assoc]
  have h0 := (distribHaarChar_pos (A := A) (g := u)).ne'
  push_cast
  rw [mul_inv_cancel₀ (by exact_mod_cast h0), one_mul]

theorem lint_smul_gen (μ : Measure A) [μ.IsAddHaarMeasure] [μ.Regular] (u : G) (g : A → ℝ≥0∞) :
    ∫⁻ y, g y ∂μ = (distribHaarChar A u : ℝ≥0∞) * ∫⁻ y, g (u • y) ∂μ := by
  have e := lintegral_map_equiv g (MeasurableEquiv.smul u (α := A)) (μ := μ)
  simp only [MeasurableEquiv.smul_apply] at e
  rw [← e, map_smul_gen, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, ← mul_assoc]
  have h0 := (distribHaarChar_pos (A := A) (g := u)).ne'
  rw [← ENNReal.coe_mul, mul_inv_cancel₀ h0, ENNReal.coe_one, one_mul]
end gen

instance dx_isAddHaarMeasure (D : Ms x) : D.dx.IsAddHaarMeasure := D.haar

theorem B_eq (c : x.K) (hc : c ≠ 0) : (Units.mk0 c hc) • {a : x.K | ‖a‖ ≤ 1} = {a : x.K | ‖a‖ ≤ ‖c‖} := by
  ext a
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  simp only [Set.mem_ofPred_eq, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, smul_eq_mul, norm_mul,
    norm_inv]
  rw [inv_mul_le_iff₀ (norm_pos_iff.2 hc), mul_one]

theorem B_ne0 (D : Ms x) : D.dx {a : x.K | ‖a‖ ≤ 1} ≠ 0 := by
  have e : {a : x.K | ‖a‖ ≤ 1} = Metric.closedBall 0 1 := by ext; simp
  rw [e]
  exact (IsUltrametricDist.isOpen_closedBall (0 : x.K) one_ne_zero).measure_ne_zero _ ⟨0, by simp⟩

theorem B_fin (D : Ms x) : D.dx {a : x.K | ‖a‖ ≤ 1} ≠ ⊤ := by
  have e : {a : x.K | ‖a‖ ≤ 1} = Metric.closedBall 0 1 := by ext; simp
  rw [e]
  exact (isCompact_closedBall (0 : x.K) 1).measure_lt_top.ne

theorem chi_K (D : Ms x) (c : x.K) (hc : c ≠ 0) :
    distribHaarChar x.K (Units.mk0 c hc) = ‖c‖₊ := by
  refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := D.dx) (B_ne0 D) (B_fin D) ?_
  rw [B_eq c hc]
  obtain ⟨k, hk⟩ := ArtinGaloisProofs.SplitUnramifiedVector.exists_norm_eq_zpow₂ hc
  have h1 : D.dx {a : x.K | ‖a‖ ≤ ‖c‖} = ENNReal.ofReal ‖c‖ * D.dx {a | ‖a‖ ≤ 1} := by
    have := ArtinGaloisProofs.SplitUnramifiedVector.hball (F := x.F) (v := x.v) D.dx k
    rw [hk]; exact this
  rw [h1]
  congr 1
  exact ENNReal.ofReal_eq_coe_nnreal (norm_nonneg c)

instance dx_sigmaFinite (D : Ms x) : SigmaFinite D.dx := ArtinGaloisProofs.SplitUnramifiedVector.sfin D

theorem int_K (D : Ms x) {c : x.K} (hc : c ≠ 0) (g : x.K → ℂ) :
    ∫ t, g t ∂D.dx = (‖c‖ : ℂ) * ∫ θ, g (c * θ) ∂D.dx := by
  rw [int_smul_gen D.dx (Units.mk0 c hc) g, chi_K D c hc]
  rfl

theorem lint_K (D : Ms x) {c : x.K} (hc : c ≠ 0) (g : x.K → ℝ≥0∞) :
    ∫⁻ t, g t ∂D.dx = ENNReal.ofReal ‖c‖ * ∫⁻ θ, g (c * θ) ∂D.dx := by
  rw [lint_smul_gen D.dx (Units.mk0 c hc) g, chi_K D c hc, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg c)]
  rfl

theorem chi_E (D : Ms x) (k : ℕ) (c : x.K) (hc : c ≠ 0) :
    distribHaarChar (Fin k → x.K) (Units.mk0 c hc) = ‖c‖₊ ^ k := by
  set B : Set x.K := {a : x.K | ‖a‖ ≤ 1}
  have hB : MeasurableSet B := ArtinGaloisProofs.SplitUnramifiedVector.measurableSet_norm_le 1
  have e0 : (Measure.pi fun _ : Fin k => D.dx) (Set.univ.pi fun _ => B) = D.dx B ^ k := by
    rw [Measure.pi_pi]; simp
  refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := Measure.pi fun _ : Fin k => D.dx)
    (s := Set.univ.pi fun _ => B) (by rw [e0]; exact pow_ne_zero _ (B_ne0 D))
    (by rw [e0]; exact ENNReal.pow_ne_top (B_fin D)) ?_
  have e1 : (Units.mk0 c hc) • (Set.univ.pi fun _ : Fin k => B) = Set.univ.pi fun _ => (Units.mk0 c hc) • B := by
    ext y
    simp only [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_pi, Set.mem_univ, true_implies]
    rfl
  rw [e1, Measure.pi_pi, e0, ← distribHaarChar_mul D.dx, chi_K D c hc]
  simp [mul_pow]

theorem int_E (D : Ms x) (k : ℕ) {c : x.K} (hc : c ≠ 0) (g : (Fin k → x.K) → ℂ) :
    ∫ r, g r ∂Measure.pi (fun _ => D.dx) = (‖c‖ ^ k : ℂ) * ∫ ρ, g (c • ρ) ∂Measure.pi (fun _ => D.dx) := by
  rw [int_smul_gen (Measure.pi fun _ => D.dx) (Units.mk0 c hc) g, chi_E D k c hc]
  push_cast
  rfl

theorem lint_E (D : Ms x) (k : ℕ) {c : x.K} (hc : c ≠ 0) (g : (Fin k → x.K) → ℝ≥0∞) :
    ∫⁻ r, g r ∂Measure.pi (fun _ => D.dx) = ENNReal.ofReal (‖c‖ ^ k) * ∫⁻ ρ, g (c • ρ) ∂Measure.pi (fun _ => D.dx) := by
  rw [lint_smul_gen (Measure.pi fun _ => D.dx) (Units.mk0 c hc) g, chi_E D k c hc,
    ENNReal.ofReal_eq_coe_nnreal (pow_nonneg (norm_nonneg c) k)]
  push_cast
  rfl

end ArtinGaloisProofs.ShellIntegralChangeOfVariables
