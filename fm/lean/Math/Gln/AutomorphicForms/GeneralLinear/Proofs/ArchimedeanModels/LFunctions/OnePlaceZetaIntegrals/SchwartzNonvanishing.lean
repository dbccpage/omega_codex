import Mathlib

open MeasureTheory Filter Set
open scoped Classical Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.InvariantInnerProductCoefficients

variable {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem nz (ν : Measure E) [ν.IsAddHaarMeasure] (h : (ι → E) → ℂ) (p : E) (hc : ContinuousAt h fun _ => p) (h0 : h (fun _ => p) ≠ 0) :
    ∃ Ψ : 𝓢(E, ℂ), Integrable (fun X : ι → E => (∏ j, Ψ (X j)) * h X) (Measure.pi fun _ : ι => ν) →
      ∫ X : ι → E, (∏ j, Ψ (X j)) * h X ∂Measure.pi (fun _ : ι => ν) ≠ 0 := by
  set c := h fun _ => p with hcd
  have hS : {X : ι → E | 1 / 2 < (h X / c).re} ∈ 𝓝 (fun _ : ι => p) := by
    have h1 : ContinuousAt (fun X => (h X / c).re) fun _ => p := Complex.continuous_re.continuousAt.comp (hc.div_const c)
    apply h1.preimage_mem_nhds
    apply Ioi_mem_nhds
    show 1 / 2 < (h (fun _ => p) / c).re
    rw [← hcd, div_self h0]; norm_num
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hS
  let f : ContDiffBump p := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have hcs : HasCompactSupport fun x => (f x : ℂ) := f.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
  have hsm : ContDiff ℝ (⊤ : ℕ∞) fun x => (f x : ℂ) := Complex.ofRealCLM.contDiff.comp f.contDiff
  refine ⟨hcs.toSchwartzMap hsm, fun hI hz => ?_⟩
  have hv : ∀ x, (hcs.toSchwartzMap hsm) x = (f x : ℂ) := fun x => rfl
  simp_rw [hv] at hI hz
  have hI2 : Integrable (fun X : ι → E => (∏ j, (f (X j) : ℂ)) * h X / c) (Measure.pi fun _ : ι => ν) := hI.div_const c
  have hz2 : ∫ X : ι → E, (∏ j, (f (X j) : ℂ)) * h X / c ∂Measure.pi (fun _ : ι => ν) = 0 := by
    rw [integral_div, hz, zero_div]
  have hre := integral_re hI2
  rw [hz2] at hre
  have hP : Integrable (fun X : ι → E => ∏ j, f (X j)) (Measure.pi fun _ : ι => ν) :=
    Integrable.fintype_prod (f := fun _ x => f x) fun _ => f.integrable
  have hle : ∫ X : ι → E, 1 / 2 * ∏ j, f (X j) ∂Measure.pi (fun _ : ι => ν) ≤ ∫ X : ι → E, RCLike.re ((∏ j, (f (X j) : ℂ)) * h X / c) ∂Measure.pi (fun _ : ι => ν) := by
    apply integral_mono (hP.const_mul _) hI2.re
    intro X
    have e1 : RCLike.re ((∏ j, (f (X j) : ℂ)) * h X / c) = (∏ j, f (X j)) * (h X / c).re := by
      rw [mul_div_assoc, ← Complex.ofReal_prod]
      exact Complex.re_ofReal_mul _ _
    show 1 / 2 * ∏ j, f (X j) ≤ RCLike.re ((∏ j, (f (X j) : ℂ)) * h X / c)
    rw [e1, mul_comm]
    by_cases hX : ∏ j, f (X j) = 0
    · rw [hX]; simp
    · have hm : X ∈ Metric.closedBall (fun _ : ι => p) ε := by
        rw [closedBall_pi _ hε.le]
        intro j _
        have : f (X j) ≠ 0 := fun h' => hX (Finset.prod_eq_zero (Finset.mem_univ j) h')
        have h2 : X j ∈ tsupport f := subset_tsupport _ this
        rwa [f.tsupport_eq] at h2
      exact mul_le_mul_of_nonneg_left (le_of_lt (hball hm)) (Finset.prod_nonneg fun j _ => f.nonneg)
  rw [hre, integral_const_mul, integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun _ x => f x)] at hle
  have hpos : 0 < ∏ _j : ι, ∫ x, f x ∂ν := Finset.prod_pos fun _ _ => f.integral_pos
  rw [map_zero] at hle
  linarith

end GeneralLinearForms.Proofs₂.InvariantInnerProductCoefficients
