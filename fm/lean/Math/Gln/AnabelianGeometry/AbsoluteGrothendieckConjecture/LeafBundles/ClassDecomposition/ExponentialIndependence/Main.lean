import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.BaseData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.Injectivity.ExponentialIndependenceStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ExponentialIndependence.RadiusOfConvergence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ExponentialIndependence.PowerSeriesDerivatives

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open PowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]

theorem leibniz_derivative_rescale_exp_mul (a : K) (f : PowerSeries K) :
    CompatibilityTheory.PowerSeries.derivative K (rescale a (exp K) * f) = rescale a (exp K) * (C a * f + CompatibilityTheory.PowerSeries.derivative K f) := by
  rw [Derivation.leibniz, derivative_rescale_exp]
  simp only [smul_eq_mul]
  ring

theorem isRestricted_sub_powerSeries {ρ : ℝ} {f g : PowerSeries K} (hf : IsRestricted ρ f) (hg : IsRestricted ρ g) :
    IsRestricted ρ (f - g) := by
  rw [sub_eq_add_neg]; exact isRestricted.add ρ hf (isRestricted.neg ρ hg)

theorem wronskian_combination_exp_relation {m : ℕ} (lam : Fin (m + 1) → K) (hh : Fin (m + 1) → PowerSeries K)
    (hrel : ∑ i, rescale (lam i) (exp K) * hh i = 0) :
    ∑ i : Fin m, rescale (lam i.succ) (exp K) *
      (hh 0 * CompatibilityTheory.PowerSeries.derivative K (hh i.succ) - CompatibilityTheory.PowerSeries.derivative K (hh 0) * hh i.succ
        + C (lam i.succ - lam 0) * hh 0 * hh i.succ) = 0 := by
  have key : ∀ i, rescale (lam i) (exp K) * (hh 0 * (C (lam i) * hh i + CompatibilityTheory.PowerSeries.derivative K (hh i))
      - (C (lam 0) * hh 0 + CompatibilityTheory.PowerSeries.derivative K (hh 0)) * hh i)
      = hh 0 * CompatibilityTheory.PowerSeries.derivative K (rescale (lam i) (exp K) * hh i)
        - (C (lam 0) * hh 0 + CompatibilityTheory.PowerSeries.derivative K (hh 0)) * (rescale (lam i) (exp K) * hh i) := by
    intro i; rw [leibniz_derivative_rescale_exp_mul (lam i)]; ring
  have hsum : ∑ i, rescale (lam i) (exp K) * (hh 0 * (C (lam i) * hh i + CompatibilityTheory.PowerSeries.derivative K (hh i))
      - (C (lam 0) * hh 0 + CompatibilityTheory.PowerSeries.derivative K (hh 0)) * hh i) = 0 := by
    rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← map_sum, hrel]
    simp
  rw [Fin.sum_univ_succ] at hsum
  have h0 : rescale (lam 0) (exp K) * (hh 0 * (C (lam 0) * hh 0 + CompatibilityTheory.PowerSeries.derivative K (hh 0))
      - (C (lam 0) * hh 0 + CompatibilityTheory.PowerSeries.derivative K (hh 0)) * hh 0) = 0 := by ring
  rw [h0, zero_add] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_sub]
  ring

theorem rescale_exp_ne_zero (a : K) : rescale a (exp K) ≠ 0 := by
  intro h
  have := congrArg (coeff 0) h
  rw [coeff_rescale, coeff_exp] at this
  simp at this

theorem eq_zero_of_sum_rescale_exp_mul_eq_zero {p : ℕ} (hp : p.Prime) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ (m : ℕ) (lam : Fin m → K) (hh : Fin m → PowerSeries K),
    (∀ i j, i ≠ j → expConvergenceRadius p < ρ * ‖lam i - lam j‖) → (∀ i, IsRestricted ρ (hh i)) →
    ∑ i, rescale (lam i) (exp K) * hh i = 0 → ∀ i, hh i = 0 := by
  intro m
  induction m with
  | zero => intro lam hh _ _ _ i; exact i.elim0
  | succ m ih =>
    intro lam hh hsep htate hrel
    have hsepS : ∀ i j : Fin m, i ≠ j → expConvergenceRadius p < ρ * ‖lam i.succ - lam j.succ‖ :=
      fun i j hij => hsep _ _ (fun h => hij (Fin.succ_injective _ h))
    have hS : ∀ i : Fin m, hh i.succ = 0 := by
      by_cases h0 : hh 0 = 0
      · refine ih (fun i => lam i.succ) (fun i => hh i.succ) hsepS (fun i => htate _) ?_
        rw [Fin.sum_univ_succ, h0, mul_zero, zero_add] at hrel
        exact hrel
      · have hk := ih (fun i => lam i.succ)
          (fun i => hh 0 * CompatibilityTheory.PowerSeries.derivative K (hh i.succ) - CompatibilityTheory.PowerSeries.derivative K (hh 0) * hh i.succ
            + C (lam i.succ - lam 0) * hh 0 * hh i.succ) hsepS
          (fun i => isRestricted.add ρ (isRestricted_sub_powerSeries
              (isRestricted.mul ρ (htate 0) (deriv_restricted hρ (htate _)))
              (isRestricted.mul ρ (deriv_restricted hρ (htate 0)) (htate _)))
            (isRestricted.mul ρ (isRestricted.mul ρ (isRestricted_C ρ _) (htate 0)) (htate _)))
          (wronskian_combination_exp_relation lam hh hrel)
        intro i
        have hki := hk i
        have hw : hh 0 * CompatibilityTheory.PowerSeries.derivative K (rescale (lam i.succ - lam 0) (exp K) * hh i.succ)
            = CompatibilityTheory.PowerSeries.derivative K (hh 0) * (rescale (lam i.succ - lam 0) (exp K) * hh i.succ) := by
          rw [leibniz_derivative_rescale_exp_mul, ← sub_eq_zero]
          linear_combination (rescale (lam i.succ - lam 0) (exp K)) * hki
        obtain ⟨c, hc⟩ := exists_eq_C_mul_of_wronskian_eq_zero h0 hw
        have hG : IsRestricted ρ (rescale (lam i.succ - lam 0) (exp K) * hh i.succ) := by
          rw [hc]; exact isRestricted.mul ρ (isRestricted_C ρ c) (htate 0)
        have hμ : expConvergenceRadius p < ρ * ‖lam i.succ - lam 0‖ := hsep _ _ (Fin.succ_ne_zero i)
        exact eq_zero_of_restricted_exp_mul hp hpK hρ _ hμ _ (htate _) hG
    have h0 : hh 0 = 0 := by
      rw [Fin.sum_univ_succ] at hrel
      simp only [hS, mul_zero, Finset.sum_const_zero, add_zero] at hrel
      rcases mul_eq_zero.1 hrel with h | h
      · exact absurd h (rescale_exp_ne_zero _)
      · exact h
    intro i
    exact Fin.cases h0 (fun j => hS j) i

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open PowerSeries

theorem ExpInd_thm (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [CharZero Cp] (p : ℕ) : expIndependentOverTate Cp p := by
  intro hp hpK ρ hρ m lam hh hsep htate hrel
  exact eq_zero_of_sum_rescale_exp_mul_eq_zero hp hpK hρ m lam hh hsep
    (fun i => (isRestricted_iff' ρ (hh i)).2 (htate i)) hrel

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
