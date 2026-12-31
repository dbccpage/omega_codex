import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BorelZetaIntegral.MatrixIntegrability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BorelZetaIntegralFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {n : ℕ}

theorem phi_meas : Measurable fun x : (Tri n → K) × GL (Fin n) K => (of.symm (tri x.1 * x.2.val) : Mx n K) := by
  refine measurable_pi_lambda fun a => measurable_pi_lambda fun c => ?_
  show Measurable fun x : (Tri n → K) × GL (Fin n) K => ∑ d, tri x.1 a d * x.2.val d c
  refine Finset.measurable_sum _ fun d _ => Measurable.mul ?_ ?_
  · by_cases h : a ≤ d
    · simp only [tri, of_apply, dif_pos h]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [tri, of_apply, dif_neg h]
      exact measurable_const
  · have h : Continuous fun κ : GL (Fin n) K => κ.val d c :=
      (Units.continuous_val (M := Matrix (Fin n) (Fin n) K)).matrix_elem d c
    exact h.measurable.comp measurable_snd

theorem core (μ : Measure K) [μ.IsAddHaarMeasure] {χ : ℕ → Kˣ → ℂ} (hχ : IsModerateCharacterFamily χ) (f : GL (Fin n) K → ℂ) (hI : Ind χ f)
    (ν : Measure (GL (Fin n) K)) [IsProbabilityMeasure ν] (hνa : ∀ᵐ κ ∂ν, ‖κ.val.det‖ = 1)
    (cib : ℝ) (hcib : 0 < cib) (hmap : (((Measure.pi fun _ : Tri n => μ).withDensity fun b =>
      ENNReal.ofReal (∏ i : Fin n, ‖b (dgT i)‖ ^ i.val)).prod ν).map (fun x => of.symm (tri x.1 * x.2.val)) =
        ENNReal.ofReal cib • muM μ n n)
    (Ψ : Mx n K → ℂ) (s : ℂ) (hGi : Integrable (GG f Ψ s) (muM μ n n)) (hGm : Measurable (GG f Ψ s))
    (hZi : Integrable (borelZetaIntegrand χ Ψ s) (Measure.pi fun _ : Tri n => μ))
    (N : ℕ) (y : Fin N → GL (Fin n) K) (t : Fin N → Fin n → Kˣ) (c : ℂ) (hy : ∀ r, Uni (y r) ∧ ∀ i, ‖(t r i).val‖ = 1)
    (hR : ∀ x : Matrix (Fin n) (Fin n) K, ∫ κ, f κ * Ψ (of.symm (x * κ.val)) ∂ν =
      c * ∑ r, (∏ i : Fin n, χ i (t r i)) * Ψ (x * (y r * dg (t r)).val))
    (e : Fin N → (Tri n → K) ≃ᵐ (Tri n → K)) (he : ∀ r, MeasurePreserving (e r) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) ∧
      ∀ b, tri (e r b) = tri b * (y r * dg (t r)).val) :
    ∫ x, GG f Ψ s x ∂muM μ n n = cib⁻¹ * (c * (N * ∫ b, borelZetaIntegrand χ Ψ s b ∂Measure.pi fun _ => μ)) := by
  set g : (Tri n → K) → NNReal := fun b => (∏ i : Fin n, ‖b (dgT i)‖ ^ i.val).toNNReal with hg
  have hgm : Measurable g := by
    refine Measurable.real_toNNReal (Finset.measurable_prod _ fun i _ => ?_)
    exact (measurable_norm.comp (measurable_pi_apply _)).pow_const _
  set P := ((Measure.pi fun _ : Tri n => μ).withDensity fun b => (g b : ℝ≥0∞)).prod ν with hP
  have hP' : ((Measure.pi fun _ : Tri n => μ).withDensity fun b =>
      ENNReal.ofReal (∏ i : Fin n, ‖b (dgT i)‖ ^ i.val)).prod ν = P := rfl
  rw [hP'] at hmap
  have h1 : ∫ x, GG f Ψ s x ∂(P.map fun x => of.symm (tri x.1 * x.2.val)) = cib * ∫ x, GG f Ψ s x ∂muM μ n n := by
    rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal hcib.le, Complex.real_smul]
  have hint : Integrable (fun x => GG f Ψ s (of.symm (tri x.1 * x.2.val))) P := by
    have := hGi.smul_measure (c := ENNReal.ofReal cib) ENNReal.ofReal_ne_top
    rw [← hmap] at this
    exact (integrable_map_measure hGm.aestronglyMeasurable phi_meas.aemeasurable).1 this
  rw [integral_map phi_meas.aemeasurable hGm.aestronglyMeasurable, integral_prod _ hint,
    integral_withDensity_eq_integral_smul hgm] at h1
  have hpt : ∀ b, g b • ∫ κ, GG f Ψ s (of.symm (tri (b, κ).1 * (b, κ).2.val)) ∂ν = c * ∑ r, borelZetaIntegrand χ Ψ s (e r b) := by
    intro b
    rw [NNReal.smul_def, Complex.real_smul, hg, Real.coe_toNNReal _ (by positivity)]
    by_cases hb : ∀ i, b (dgT i) ≠ 0
    · rw [← integral_const_mul]
      rw [integral_congr_ae (hνa.mono fun κ hκ => pw hI κ hκ b hb Ψ s), integral_const_mul]
      have := hR (tri b)
      rw [this]
      simp only [fun r => pe hχ b hb (y r) (t r) (hy r).1 (hy r).2 (e r b) ((he r).2 b) Ψ s]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    · simp only [pz0 b hb, integral_zero, mul_zero]
      rw [Finset.sum_eq_zero fun r _ => pz1 b hb (y r) (t r) (hy r).1 (e r b) ((he r).2 b) Ψ s, mul_zero]
  simp only [hpt] at h1
  rw [integral_const_mul, integral_finsetSum _ fun r _ => (show Integrable (fun a => borelZetaIntegrand χ Ψ s (e r a)) _ from
    ((he r).1.integrable_comp_emb (e r).measurableEmbedding).2 hZi)] at h1
  simp only [fun r => (he r).1.integral_comp' (borelZetaIntegrand χ Ψ s), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h1
  have hc0 : (cib : ℂ) ≠ 0 := by exact_mod_cast hcib.ne'
  rw [h1, ← mul_assoc, Complex.ofReal_inv, inv_mul_cancel₀ hc0, one_mul]
end

end GeneralLinearForms.GodementJacquet.BorelZetaIntegralFormula
