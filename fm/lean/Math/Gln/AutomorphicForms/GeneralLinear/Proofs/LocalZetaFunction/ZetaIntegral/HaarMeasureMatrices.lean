import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ZetaIntegralAtPlace
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ZetaConvergence.Fubini

open Filter Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaInvariantMeasure
open GeneralLinearForms.GodementJacquet GeneralLinearForms.Proofs₂.L_j35

section abs
variable {Γ X : Type} [Group Γ] [MeasurableSpace Γ] [MeasurableMul₂ Γ] [MeasurableInv Γ] [MeasurableSpace X]

theorem key (l : Measure Γ) [SFinite l] [l.IsMulRightInvariant] (ν : Measure X) [SFinite ν] (J : X → Γ) (hJ : Measurable J)
    (A : Set Γ) (hA : MeasurableSet A) (V : ℝ≥0∞) (hV : ∀ y, ν {x | y * (J x)⁻¹ ∈ A} = V) :
    ((l.restrict A).prod ν).map (fun p => p.1 * J p.2) = V • l := by
  have hm : Measurable (fun p : Γ × X => p.1 * J p.2) := measurable_fst.mul (hJ.comp measurable_snd)
  ext s hs
  rw [Measure.map_apply hm hs, Measure.smul_apply, smul_eq_mul, Measure.prod_apply_symm (hm hs)]
  have hT : MeasurableSet {p : Γ × X | p.1 ∈ s ∧ p.1 * (J p.2)⁻¹ ∈ A} :=
    (measurable_fst hs).inter ((measurable_fst.mul (hJ.comp measurable_snd).inv) hA)
  have h1 : ∀ x, (l.restrict A) ((fun y => (y, x)) ⁻¹' ((fun p : Γ × X => p.1 * J p.2) ⁻¹' s)) =
      l ((fun y => (y, x)) ⁻¹' {p : Γ × X | p.1 ∈ s ∧ p.1 * (J p.2)⁻¹ ∈ A}) := by
    intro x
    rw [Measure.restrict_apply ((hm hs).preimage (by fun_prop)),
      ← measure_preimage_mul_right l (J x) ((fun y => (y, x)) ⁻¹' {p : Γ × X | p.1 ∈ s ∧ p.1 * (J p.2)⁻¹ ∈ A})]
    congr 1
    ext y
    simp
  simp_rw [h1]
  rw [← Measure.prod_apply_symm hT, Measure.prod_apply hT]
  have h2 : ∀ y, ν (Prod.mk y ⁻¹' {p : Γ × X | p.1 ∈ s ∧ p.1 * (J p.2)⁻¹ ∈ A}) = s.indicator (fun _ => V) y := by
    intro y
    by_cases hy : y ∈ s
    · rw [Set.indicator_of_mem hy, ← hV y]
      congr 1
      ext x
      simp [hy]
    · rw [Set.indicator_of_notMem hy]
      convert measure_empty (μ := ν)
      ext x
      simp [hy]
  simp_rw [h2]
  rw [lintegral_indicator hs, setLIntegral_const]

theorem key_int (l : Measure Γ) [SFinite l] [l.IsMulRightInvariant] (ν : Measure X) [SFinite ν] (J : X → Γ) (hJ : Measurable J)
    (A : Set Γ) (hA : MeasurableSet A) (V : ℝ≥0∞) (hV : ∀ y, ν {x | y * (J x)⁻¹ ∈ A} = V) (hV' : V ≠ ∞)
    (H : Γ → ℂ) (hH : Integrable H l) : ∫ y in A, ∫ x, H (y * J x) ∂ν ∂l = V.toReal * ∫ y, H y ∂l := by
  have hm : Measurable (fun p : Γ × X => p.1 * J p.2) := measurable_fst.mul (hJ.comp measurable_snd)
  have e := key l ν J hJ A hA V hV
  have h1 : Integrable H (((l.restrict A).prod ν).map (fun p => p.1 * J p.2)) := by
    rw [e]; exact hH.smul_measure hV'
  have h2 := (integrable_map_measure h1.aestronglyMeasurable hm.aemeasurable).1 h1
  have h3 := integral_prod _ h2
  have h4 := integral_map hm.aemeasurable h1.aestronglyMeasurable
  rw [e, integral_smul_measure] at h4
  simp only [Function.comp] at h3
  rw [← h3, ← h4]
  simp
end abs

section loc
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {n : ℕ}

def dn (x : Mx n K) : ℝ≥0∞ := ENNReal.ofReal ((‖(of x).det‖ ^ n)⁻¹)
theorem continuous_det_of₂ : Continuous fun x : Mx n K => (of x).det := (continuous_id : Continuous fun y : Matrix (Fin n) (Fin n) K => y).matrix_det
theorem dn_meas : Measurable (dn : Mx n K → ℝ≥0∞) :=
  ENNReal.measurable_ofReal.comp ((continuous_det_of₂.norm.pow n).measurable.inv)
def nu (μ : Measure K) (n : ℕ) : Measure (Mx n K) := (muM μ n n).withDensity dn
def RightMulByUnit (w : GL (Fin n) K) (x : Mx n K) : Mx n K := of.symm (of x * w.val)
theorem Rw_cont (w : GL (Fin n) K) : Continuous (RightMulByUnit w) :=
  ((continuous_id : Continuous fun y : Matrix (Fin n) (Fin n) K => y).matrix_mul continuous_const)
theorem Rw_meas (w : GL (Fin n) K) : Measurable (RightMulByUnit w) := (Rw_cont w).measurable

theorem nu_map (μ : Measure K) (w : GL (Fin n) K)
    (h : (muM μ n n).map (fun x => of.symm (of x * w.val)) = ENNReal.ofReal (‖w.val.det‖⁻¹ ^ n) • muM μ n n) :
    (nu μ n).map (RightMulByUnit w) = nu μ n := by
  have hw : ‖w.val.det‖ ≠ 0 := norm_ne_zero_iff.2 ((isUnit_iff_isUnit_det _).1 w.isUnit).ne_zero
  ext S hS
  rw [Measure.map_apply (Rw_meas w) hS, nu, withDensity_apply _ ((Rw_meas w) hS), withDensity_apply _ hS,
    ← lintegral_indicator ((Rw_meas w) hS), ← lintegral_indicator hS]
  have e : ∀ x, (RightMulByUnit w ⁻¹' S).indicator dn x = ENNReal.ofReal (‖w.val.det‖ ^ n) * S.indicator dn (RightMulByUnit w x) := by
    intro x
    by_cases hx : RightMulByUnit w x ∈ S
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ RightMulByUnit w ⁻¹' S from hx)]
      unfold dn RightMulByUnit
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have e1 : (of (of.symm (of x * w.val))).det = (of x).det * w.val.det := det_mul _ _
      rw [e1, norm_mul, mul_pow, mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hw), mul_one]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show x ∉ RightMulByUnit w ⁻¹' S from hx), mul_zero]
  simp_rw [e]
  rw [lintegral_const_mul _ (show Measurable fun a => S.indicator dn (RightMulByUnit w a) from (dn_meas.indicator hS).comp (Rw_meas w)),
    ← lintegral_map (dn_meas.indicator hS) (Rw_meas w)]
  have h' : (muM μ n n).map (RightMulByUnit w) = ENNReal.ofReal (‖w.val.det‖⁻¹ ^ n) • muM μ n n := h
  rw [h', lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
    mul_inv_cancel₀ hw, one_pow, ENNReal.ofReal_one, one_mul]
end loc

end GeneralLinearForms.Proofs₂.LocalZetaInvariantMeasure
