import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateComponents.ComponentAverages

open Matrix MeasureTheory
open ModelCorollaries.Statement (Rep mat mat_inv mat_apply)
open Subgroup (connectedComponentOfOne)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link.SatoTateGroupIdentification
open GeneralLinearForms.Twisted (UnitaryMatrixGroup₂)
open GeneralLinearForms.Link.ST (Irr Scalar traceNormSq)
open GeneralLinearForms.Link.SatoTateComponents (LieIrr)

namespace triA
def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * t * Complex.I)
@[fun_prop] theorem continuous_e : Continuous e := by unfold e; fun_prop
theorem e_add (s t : ℝ) : e (s + t) = e s * e t := by rw [e, e, e, ← Complex.exp_add]; congr 1; push_cast; ring
theorem norm_e (t : ℝ) : ‖e t‖ = 1 := by simpa [e] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

theorem shift (h : ℝ → ℂ) {u w : ℂ} (a : ‖u‖ = 1) (b : ‖w‖ = 1) : ∫ t in (0 : ℝ)..1, h ‖w + e t * u‖ = avg 0 h := by
  have w0 : w ≠ 0 := by rintro rfl; simp at b
  obtain ⟨θ, k⟩ := (Complex.norm_eq_one_iff (u / w)).1 (by simp [a, b])
  have k' : u = w * e (θ / (2 * Real.pi)) := by
    rw [mul_comm, ← div_eq_iff w0, ← k, e]; congr 1; have := Complex.ofReal_ne_zero.2 Real.pi_ne_zero; push_cast; field_simp
  have p : Function.Periodic (fun t => h ‖1 + e t‖) 1 := fun t => by simp [e_add, show e 1 = 1 by simp [e]]
  have := p.intervalIntegral_add_eq (θ / (2 * Real.pi)) 0
  rw [zero_add] at this
  simp only [k', mul_left_comm _ w, ← mul_one_add, norm_mul, b, one_mul, ← e_add]
  rw [intervalIntegral.integral_comp_add_right (fun t => h ‖1 + e t‖), zero_add, add_comm 1, this]; rfl

theorem avg_sq : avg 0 (fun t => t ^ 2) = 2 := by
  have := congr($(shift (fun t => t ^ 2) (u := 1) (w := 1) (by simp) (by simp)) + $(shift (fun t => t ^ 2) (u := -1) (w := 1) (by simp) (by simp)))
  rw [← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_congr (g := fun _ => 4) fun t _ => ?_] at this
  · simp at this; linear_combination -this / 2
  · have := parallelogram_law_with_norm ℂ 1 (e t)
    simp only [norm_e, norm_one, mul_one, mul_neg, ← sub_eq_add_neg] at this ⊢
    norm_cast; linarith

theorem avg_two (h : ℝ → ℂ) : avg 2 h = (h 2 + h 0) / 2 := by
  simp [avg, Finset.sum_range_succ, one_add_one_eq_two]

theorem inner (h : ℝ → ℂ) (M : UnitaryMatrixGroup₂ 2) (σ : Equiv.Perm (Fin 2)) (z : ∀ i j, i ≠ σ j → M.1 i j = 0) :
    ∫ t in (0 : ℝ)..1, h ‖M.1 1 1 + e t * M.1 0 0‖ = ‖M.1 0 0‖ * (avg 0 h - h 0) + h 0 := by
  have k : ∀ σ : Equiv.Perm (Fin 2), (0 ≠ σ 0 ∧ 1 ≠ σ 1) ∨ (0 ≠ σ 1 ∧ 1 ≠ σ 0) := by decide
  rcases k σ with k | k
  · simp [z _ _ k.1, z _ _ k.2]
  · have n (i) : ‖M.1 i 0‖ ^ 2 + ‖M.1 i 1‖ ^ 2 = 1 := by
      have := congr($(M.2.2) i i)
      simp only [mul_apply, Fin.sum_univ_two, star_apply, Complex.star_def, Complex.mul_conj', one_apply_eq] at this
      exact_mod_cast this
    have a : ‖M.1 0 0‖ = 1 := by simpa [z _ _ k.1, pow_eq_one_iff_of_nonneg] using n 0
    have b : ‖M.1 1 1‖ = 1 := by simpa [z _ _ k.2, pow_eq_one_iff_of_nonneg] using n 1
    simp [shift h a b, a]
end triA
open triA

theorem tri_of_monomial : SatoTateComponents.ForLie fun Γ _ _ _ => ∀ [MeasurableSpace Γ] [BorelSpace Γ] (μ : Measure Γ) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (ρ : Rep Γ 2), Irr ρ →
    Monomial ρ.1.range → Tri μ ρ 2 0 := fun Γ _ _ _ _ _ _ _ _ μ _ _ ρ irr ⟨V, p, q⟩ => by
  have := GaussianFoundations.Lie.IsLie.secondCountable Γ
  have c (i j) : Continuous fun x => (V⁻¹ * ρ x * V).1 i j := by fun_prop
  have key (h : ℝ → ℂ) (ch : Continuous h) : ∫ x, h ‖(ρ x).1.trace‖ ∂μ = (∫ x, (‖(V⁻¹ * ρ x * V).1 0 0‖ : ℂ) ∂μ) * (avg 0 h - h 0) + h 0 := by
    have a (t : ℝ) : ∫ x, h ‖(V⁻¹ * ρ x * V).1 1 1 + e t * (V⁻¹ * ρ x * V).1 0 0‖ ∂μ = ∫ x, h ‖(ρ x).1.trace‖ ∂μ := by
      have u : e (t / 2) * conj (e (t / 2)) = 1 := by simp [Complex.mul_conj', norm_e]
      let s : UnitaryMatrixGroup₂ 2 := ⟨diagonal ![e (t / 2), conj (e (t / 2))], mem_unitaryGroup_iff.2 (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, u, mul_comm (conj _)])⟩
      obtain ⟨g, k⟩ := q s (isDiag_diagonal _) (by simp [s, u])
      rw [← integral_mul_left_eq_self (fun x => h ‖(ρ x).1.trace‖) g]
      congr 1; ext x; congr 1
      have : (ρ (g * x)).1.trace = (s.1 * (V⁻¹ * ρ x * V).1).trace := by
        rw [map_mul, show ρ g = _ from k, show V * s * V⁻¹ * ρ x = V * (s * (V⁻¹ * ρ x)) by group]
        exact (trace_mul_comm ..).trans congr(trace $(Matrix.mul_assoc ..))
      rw [this, ← one_mul ‖trace _‖, ← norm_e (t / 2), ← norm_mul, trace_fin_two, diagonal_mul, diagonal_mul, ← add_halves t, e_add, add_halves]
      congr 1; simp only [cons_val_zero, cons_val_one]
      linear_combination (-(V⁻¹ * ρ x * V).1 1 1) * u
    have b := intervalIntegral_integral_swap (μ := μ) (a := 0) (b := 1) (f := fun t x => h ‖(V⁻¹ * ρ x * V).1 1 1 + e t * (V⁻¹ * ρ x * V).1 0 0‖) (by
      rw [Measure.restrict_prod_eq_prod_univ]
      exact (ContinuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_univ) (by fun_prop)).mono_set (Set.prod_mono_left Set.uIoc_subset_uIcc))
    simp only [a, fun x => inner h _ _ (p (ρ x) ⟨x, rfl⟩).choose_spec] at b
    rw [integral_add (SatoTateComponents.integrable μ (by fun_prop)) (integrable_const _), integral_mul_const] at b
    simpa using b
  have := key (fun t => t ^ 2) (by fun_prop)
  simp only [← ST.traceNormSq_eq_norm_trace_sq, ModelCorollaries.Statement.SatoTateLaw₂.integral_of_mean μ (ST.isChar_traceNormSq ρ).continuous irr.mean, avg_sq] at this
  intro h ch
  rw [key h ch, avg_two]
  push_cast at this
  linear_combination -(avg 0 h - h 0) / 2 * this

end GeneralLinearForms.Link.SatoTateGroupIdentification
