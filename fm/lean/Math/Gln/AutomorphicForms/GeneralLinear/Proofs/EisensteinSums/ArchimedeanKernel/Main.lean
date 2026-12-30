import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.ArchimedeanKernel.FiniteDifferences

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanKernelExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

lemma near {g y : GL (Fin (m + 1)) (EE k)} {δ ε : ℝ} (h1 : δ ≤ 1) (h3 : δ ≤ ε / 3) (hg : ‖g.val - 1‖ ≤ δ)
    (hy : ‖(g⁻¹ * y).val - 1‖ ≤ δ) : ‖y.val - 1‖ ≤ ε := by
  have e : y.val - 1 = (g.val - 1) * ((g⁻¹ * y).val - 1) + (g.val - 1) + ((g⁻¹ * y).val - 1) := by
    have : g.val * (g⁻¹ * y).val = y.val := by rw [← Units.val_mul, mul_inv_cancel_left]
    rw [sub_mul, mul_sub, this]; noncomm_ring
  rw [e]
  have a := norm_add_le ((g.val - 1) * ((g⁻¹ * y).val - 1) + (g.val - 1)) ((g⁻¹ * y).val - 1)
  have b := norm_add_le ((g.val - 1) * ((g⁻¹ * y).val - 1)) (g.val - 1)
  have c := norm_mul_le (g.val - 1) ((g⁻¹ * y).val - 1)
  have d := mul_le_mul hg hy (norm_nonneg _) ((norm_nonneg _).trans hg)
  have : δ * δ ≤ δ := by nlinarith [(norm_nonneg _).trans hg]
  linarith

theorem main : AdelicAnalysis.St_psi → ReductionTheory.St_mat → ArchimedeanHaarUnimodular → ArchimedeanKirillovLemma → GardingSmoothVectorDensity → SmoothVectorFiniteDifferenceBound → St_l1 → St_kern := by
  intro _ _ _ hki hgd hfd hl1 k _ _ m c r ε ν _ hc hε
  obtain ⟨ρ, hρ, hn, hcont⟩ := hl1 k (m + 1) r ν
  obtain ⟨a, ac, a1, aU, aS, aK⟩ := hki k m c ε hc hε
  have hδ : 0 < min 1 (ε / 3) := lt_min one_pos (by linarith)
  obtain ⟨v, vc, vs, v0, vsup, vI⟩ := bump ν hδ
  have bc : Continuous fun x => (v x : ℂ) := Complex.continuous_ofReal.comp vc
  have bs : HasCompactSupport fun x => (v x : ℂ) := vs.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
  have hb : MemLp (fun x => (v x : ℂ)) 1 (mu ν r) := by
    rw [memLp_one_iff_integrable, int_iff]
    exact ((continuous_matrixSize₃.pow r).smul bc).integrable_of_hasCompactSupport bs.smul_left
  obtain ⟨w, wS, wmem⟩ := hgd k (m + 1) _ ρ (hb.toLp _) _ (hcont _ hb bc bs) hδ
  have hw : w ∈ NormalisedKernelSet ν r ε := by
    refine wmem _ isClosed_kernelSupportSet convex_SS fun g hg => mem_SS_of_nonneg_of_integral_eq_one _ (fun x => v (g⁻¹ * x)) ?_ (fun x => v0 _)
      (fun x hx => near (min_le_left _ _) (min_le_right _ _) hg (vsup _ hx)) ?_
    · have h1 : ∀ᵐ x ∂ν, (hb.toLp _) x = (v x : ℂ) := (ac2 ν r) hb.coeFn_toLp
      have h2 := (measurePreserving_mul_left ν g⁻¹).quasiMeasurePreserving.ae h1
      filter_upwards [(ac2 ν r) (hρ g (hb.toLp _)), h2] with x h3 h4
      rw [h3, h4]
    · rw [integral_mul_left_eq_self (fun x => v x) g⁻¹, vI]
  have hn' : ∀ y, ‖ρ y‖ ≤ 1 * nm y ^ r := fun y => by simpa using hn y
  obtain ⟨κ, κS, κK⟩ := aK _ ρ 1 r w hn' wS
  have hout := normalisedKernelSet_property w hw
  refine ⟨fun x => if ‖x.val - 1‖ ≤ ε then ‖w x‖ else 0, fun x => κ x, a, ?_, ?_, ?_, ?_,
    (Lp.stronglyMeasurable κ).measurable, ?_, ac, a1, aU, aS, ?_⟩
  · exact Measurable.ite (ball_meas ε) (Lp.stronglyMeasurable w).measurable.norm measurable_const
  · intro x; dsimp only; split_ifs
    · exact norm_nonneg _
    · exact le_rfl
  · intro x hx
    by_contra h
    exact hx (if_neg h)
  · have h1 := hw.1
    rw [integral_congr_ae (g := fun x => ((if ‖x.val - 1‖ ≤ ε then ‖w x‖ else 0 : ℝ) : ℂ))
      (by filter_upwards [hout] with x hx; rw [one_mul]; exact hx), integral_complex_ofReal] at h1
    exact_mod_cast h1
  · intro N
    obtain ⟨C', h⟩ := hfd k (m + 1) _ ρ 1 r κ hn' κS N
    exact ⟨C', fun y hy => by rw [fd_int ρ hρ]; exact ENNReal.ofReal_le_ofReal (h y hy)⟩
  · intro W C hW hWb hWU h
    obtain ⟨Λ, hΛ⟩ := exLam (ν := ν) (r := r) hW.measurable hWb
    have key := κK Λ (fun u f hu => by
      rw [hΛ, hΛ, tr_int ρ hρ, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hWU u x hu, mul_assoc]) h
    rw [hΛ, hΛ, tr_int ρ hρ] at key
    rw [key]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hout] with x hx
    rw [hx]
    split_ifs <;> simp

end GeneralLinearForms.Proofs₂.ArchimedeanKernelExistence
