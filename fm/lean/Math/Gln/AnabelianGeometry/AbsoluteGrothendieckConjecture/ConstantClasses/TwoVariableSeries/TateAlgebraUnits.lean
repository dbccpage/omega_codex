import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.TwoVariableSeries.TateAlgebraIdeals
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.TwoVariableSeries.RecursiveInequality

namespace AbsoluteGrothendieck.ConstantClassPlane
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm Filter Topology Matrix
noncomputable section

section Gauss
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] {r ρ : ℝ}

theorem norm_coeff_inv_mul_pow_le_of_recursive (hρ : 0 < ρ) {F U : PowerSeries K} (hFU : F * U = 1) (hcn : ‖PowerSeries.constantCoeff F‖ = 1)
    (j : ℕ) (hj : 1 ≤ j) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ a < j, ‖PowerSeries.coeff (a + 1) F‖ * ρ ^ (a + 1) *
      (‖PowerSeries.coeff (j - (a + 1)) U‖ * ρ ^ (j - (a + 1))) ≤ B) :
    ‖PowerSeries.coeff j U‖ * ρ ^ j ≤ B := by
  have hcoef := congrArg (PowerSeries.coeff j) hFU
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (by omega),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a F * PowerSeries.coeff b U),
    Finset.sum_range_succ'] at hcoef
  simp only [Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply] at hcoef
  have hcj : PowerSeries.constantCoeff F * PowerSeries.coeff j U =
      -∑ a ∈ Finset.range j, PowerSeries.coeff (a + 1) F * PowerSeries.coeff (j - (a + 1)) U := by
    linear_combination hcoef
  have hnorm : ‖PowerSeries.coeff j U‖ =
      ‖∑ a ∈ Finset.range j, PowerSeries.coeff (a + 1) F * PowerSeries.coeff (j - (a + 1)) U‖ := by
    have := congrArg norm hcj
    rwa [norm_mul, hcn, one_mul, norm_neg] at this
  have hρj : 0 < ρ ^ j := pow_pos hρ j
  rw [hnorm, ← le_div_iff₀ hρj]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg hB hρj.le) fun a ha => ?_
  have ha' := Finset.mem_range.mp ha
  rw [le_div_iff₀ hρj, norm_mul]
  have hp : ρ ^ j = ρ ^ (a + 1) * ρ ^ (j - (a + 1)) := by rw [← pow_add]; congr 1; omega
  rw [hp]
  calc ‖PowerSeries.coeff (a + 1) F‖ * ‖PowerSeries.coeff (j - (a + 1)) U‖ * (ρ ^ (a + 1) * ρ ^ (j - (a + 1)))
      = ‖PowerSeries.coeff (a + 1) F‖ * ρ ^ (a + 1) * (‖PowerSeries.coeff (j - (a + 1)) U‖ * ρ ^ (j - (a + 1))) := by ring
    _ ≤ B := hbound a ha'

theorem inv_conv (hρ : 0 < ρ) {F : PowerSeries K} (hconvF : Conv ρ F) (hconv1 : Conv ρ (F - 1))
    (h : g1 ρ (F - 1) < 1) : ∃ U, F * U = 1 ∧ Conv ρ U := by
  have hwF : ∀ a : ℕ, ‖PowerSeries.coeff (a + 1) F‖ * ρ ^ (a + 1) ≤ g1 ρ (F - 1) := by
    intro a
    have := g1_le hρ hconv1 (a + 1)
    simpa [PowerSeries.coeff_one] using this
  have hc1 : ‖PowerSeries.constantCoeff F - 1‖ < 1 := by
    have := g1_le hρ hconv1 0
    simp at this
    exact lt_of_le_of_lt this h
  have hcn : ‖PowerSeries.constantCoeff F‖ = 1 := by
    have e : PowerSeries.constantCoeff F = 1 + (PowerSeries.constantCoeff F - 1) := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hc1.ne'), norm_one]
    exact max_eq_left hc1.le
  have hc0 : PowerSeries.constantCoeff F ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hcn; exact zero_ne_one hcn
  have hFU : F * F⁻¹ = 1 := PowerSeries.mul_inv_cancel F hc0
  refine ⟨F⁻¹, hFU, ?_⟩
  refine tendsto_zero_of_recursive_inequality (fun a => ‖PowerSeries.coeff a F‖ * ρ ^ a) (fun a => ‖PowerSeries.coeff a F⁻¹‖ * ρ ^ a) _
    (g1_nonneg hρ.le _) h (fun j => mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le j)) ?_ hwF hconvF
    (fun j hj B hB hb => norm_coeff_inv_mul_pow_le_of_recursive hρ hFU hcn j hj B hB hb)
  simp only [pow_zero, mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
    norm_inv, hcn, inv_one, le_refl]

theorem TT_unit [CompleteSpace K] (hρ : 0 < ρ) (f : TT K ρ) (h : g1 ρ ((f : PowerSeries K) - 1) < 1) : IsUnit f := by
  have h1 : Conv ρ ((f : PowerSeries K) - 1) := by
    have := (mem_TT _).1 ((TT K ρ).sub_mem f.2 (TT K ρ).one_mem)
    rwa [abs_of_pos hρ] at this
  obtain ⟨U, hFU, hU⟩ := inv_conv hρ (conv_TT hρ f) h1 h
  have hmem : U ∈ TT K ρ := (mem_TT U).2 (by rwa [abs_of_pos hρ])
  exact isUnit_iff_exists_inv.2 ⟨⟨U, hmem⟩, Subtype.ext hFU⟩

end Gauss
end
end AbsoluteGrothendieck.ConstantClassPlane
