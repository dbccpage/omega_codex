import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RealPrincipalSeries
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.RealDerivatives.InducedFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.GodementJacquet.DifferentiationUnderIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.SmoothWordDerivatives

variable {n : ℕ}

theorem det_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (M : E → Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ a b, ContDiff ℝ ∞ fun y => M y a b) : ContDiff ℝ ∞ fun y => (M y).det := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => h _ _)

def iv (y : V n) (c e : Fin n) : ℝ := (Matrix.of y)⁻¹ c e

theorem contDiffOn_inverse_entry₂ (c e : Fin n) : ContDiffOn ℝ ∞ (fun y : V n => iv y c e) (U n) := by
  have h1 : ContDiff ℝ ∞ fun y : V n => (Matrix.of y).det := det_smooth _ fun a b => contDiff_apply_apply ℝ ℝ a b
  have h2 : ContDiff ℝ ∞ fun y : V n => (Matrix.of y).adjugate c e := by
    simp only [Matrix.adjugate_apply]
    refine det_smooth _ fun a b => ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact contDiff_const
    · exact contDiff_apply_apply ℝ ℝ a b
  have h3 : ∀ y : V n, iv y c e = ((Matrix.of y).det)⁻¹ * (Matrix.of y).adjugate c e := by
    intro y; simp [iv, Matrix.inv_def, Ring.inverse_eq_inv']
  simp only [h3]
  exact (h1.contDiffOn.inv fun y hy => hy).mul h2.contDiffOn

def un (y : V n) (hy : y ∈ U n) : GL (Fin n) ℝ :=
  ((Matrix.isUnit_iff_isUnit_det (Matrix.of y)).2 (isUnit_iff_ne_zero.2 hy)).unit

theorem entries_toUnit (y : V n) (hy : y ∈ U n) : vl (un y hy) = y := rfl

theorem toUnit_entries (h : GL (Fin n) ℝ) (hy : vl h ∈ U n) : un (vl h) hy = h := Units.ext rfl

theorem toUnit_inv_apply (y : V n) (hy : y ∈ U n) (a b : Fin n) : (un y hy).inv a b = iv y a b := by
  have : ((un y hy)⁻¹).val = ((un y hy).val)⁻¹ := Matrix.coe_units_inv _
  exact congrFun (congrFun this a) b

theorem nb (h : GL (Fin n) ℝ) : ∃ C : ℝ, ∀ᶠ y in 𝓝 (vl h), ∃ hy : y ∈ U n, HasEntriesBoundedBy C (un y hy) := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ a b, ‖vl h a b‖ < C ∧ ‖iv (vl h) a b‖ < C := by
    obtain ⟨C, hC⟩ := Finite.bddAbove_range fun q : Fin n × Fin n => max ‖vl h q.1 q.2‖ ‖iv (vl h) q.1 q.2‖
    exact ⟨C + 1, fun a b => ⟨((le_max_left _ _).trans (hC (Set.mem_range_self (a, b)))).trans_lt (lt_add_one C),
      ((le_max_right _ _).trans (hC (Set.mem_range_self (a, b)))).trans_lt (lt_add_one C)⟩⟩
  refine ⟨C, ?_⟩
  have hU := U_open.mem_nhds (mem_U h)
  have h1 : ∀ a b, ∀ᶠ y in 𝓝 (vl h), ‖y a b‖ < C := fun a b =>
    ((contDiff_apply_apply ℝ ℝ a b (n := ∞)).continuous.norm.continuousAt).eventually_lt continuousAt_const (hC a b).1
  have h2 : ∀ a b, ∀ᶠ y in 𝓝 (vl h), ‖iv y a b‖ < C := fun a b =>
    (((contDiffOn_inverse_entry₂ a b).continuousOn.continuousAt hU).norm).eventually_lt continuousAt_const (hC a b).2
  have h3 := eventually_all.2 fun a => eventually_all.2 fun b => (h1 a b).and (h2 a b)
  filter_upwards [hU, h3] with y hy h4
  exact ⟨hy, fun a b => ⟨(h4 a b).1.le, by rw [toUnit_inv_apply]; exact (h4 a b).2.le⟩⟩

def el (y : V n) (c d : Fin n) : V n →L[ℝ] ℂ := Complex.ofRealCLM.comp
  (∑ e, iv y c e • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) d).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℝ) e))

theorem inverseMulEntry_apply (y : V n) (c d : Fin n) (Y : V n) : el y c d Y = ((∑ e, iv y c e * Y e d : ℝ) : ℂ) := by
  simp [el]

theorem norm_inverseMulEntry_le (y : V n) (c d : Fin n) (C : ℝ) (hC : ∀ e, ‖iv y c e‖ ≤ C) : ‖el y c d‖ ≤ n * C := by
  have C0 : 0 ≤ n * C := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · exact mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hC ⟨0, h⟩))
  refine ContinuousLinearMap.opNorm_le_bound _ C0 fun Y => ?_
  rw [inverseMulEntry_apply, Complex.norm_real]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ e ∈ (Finset.univ : Finset (Fin n)), ‖iv y c e * Y e d‖ ≤ C * ‖Y‖ := fun e _ => by
    rw [norm_mul]
    exact mul_le_mul (hC e) ((norm_le_pi_norm (Y e) d).trans (norm_le_pi_norm Y e)) (norm_nonneg _)
      ((norm_nonneg _).trans (hC e))
  refine (Finset.sum_le_sum this).trans ?_
  simp [mul_assoc]

theorem contDiffOn_inverseMulEntry (c d : Fin n) (Y : V n) : ContDiffOn ℝ ∞ (fun y : V n => el y c d Y) (U n) := by
  have h1 : ContDiffOn ℝ ∞ (fun y : V n => ∑ e, iv y c e * Y e d) (U n) :=
    ContDiffOn.sum fun e _ => (contDiffOn_inverse_entry₂ c e).mul contDiffOn_const
  have h2 := Complex.ofRealCLM.contDiff.comp_contDiffOn h1
  refine h2.congr fun y _ => ?_
  rw [inverseMulEntry_apply]; rfl

end GeneralLinearForms.GodementJacquet.DifferentiationUnderIntegral
