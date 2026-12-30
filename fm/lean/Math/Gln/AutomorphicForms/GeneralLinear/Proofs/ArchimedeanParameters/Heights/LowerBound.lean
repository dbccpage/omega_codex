import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.Heights.InnerIntegralLowerBound
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.IwasawaDecomposition

open Filter Matrix MeasureTheory Set RamanujanSelberg
open scoped ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeightLowerBound
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.SymmetricFunctions GeneralLinearForms.Proofs₂.CharacterPolarCoordinates

theorem main : WhittakerAsymptoticLowerBound → GeneralLinearForms.ArchimedeanRankinSelberg.St_inf → GeneralLinearForms.ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → HeightBoundOfSquareIntegrability := by
  intro hasy _ _ 𝕜 _ _ _ μ hμ n ν c L x hν hc hlen hUn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨L.length, by rw [← hlen]; simp⟩
  obtain ⟨f, hf, U, C, r0, hUo, h1U, hC, hr, hW⟩ := hasy 𝕜 μ hμ (m + 1) c L x hc hlen
  obtain ⟨ε, hε, A, hI⟩ := hUn f hf
  by_contra hcon
  have hre : x.2.re ≤ -1 / 2 := not_lt.1 hcon
  obtain ⟨V, hV, B, hB, c', hc', hlow⟩ := low m (Wf μ c (L ++ [x]) f) U (hUo.mem_nhds h1U) C r0
    (x.2.re + (((m + 1 : ℕ) : ℝ) - 1) / 2) ε A hC hr hW
  obtain ⟨V0, hV0, hVo, h1V⟩ := mem_nhds_iff.1 hV
  obtain ⟨B0, hB0, hBo, h1B⟩ := mem_nhds_iff.1 hB
  have := hμ.1
  have := hν.1
  set a : ℝ := x.2.re + (((m + 1 : ℕ) : ℝ) - 1) / 2 + (x.2.re + (((m + 1 : ℕ) : ℝ) - 1) / 2) + (1 - ε) + (-((m + 1 : ℕ) : ℝ)) with ha
  have ha1 : a ≤ -1 := by rw [ha]; linarith
  have hfin := hI.2
  unfold HasFiniteIntegral at hfin
  have hT : MeasurableSet (Set.pi univ fun _ : Fin m => B0) := MeasurableSet.univ_pi fun _ => hBo.measurableSet
  have ht : Measurable (Fin.tail : (Fin (m + 1) → 𝕜) → Fin m → 𝕜) := measurable_pi_lambda fun i => measurable_pi_apply _
  have hφ : Measurable fun t : 𝕜 => ENNReal.ofReal (TruncatedPower r0 a (md t)) :=
    ENNReal.measurable_ofReal.comp ((Hf_meas r0 a).comp continuous_local_modulus.measurable)
  have hg : Measurable fun z : Fin (m + 1) → 𝕜 => ENNReal.ofReal (TruncatedPower r0 a (md (z 0))) * (Set.pi univ fun _ : Fin m => B0).indicator 1 (Fin.tail z) :=
    (hφ.comp (measurable_pi_apply 0)).mul ((measurable_one.indicator hT).comp ht)
  have key : ∫⁻ p : GL (Fin (m + 1)) 𝕜 × (Fin (m + 1) → 𝕜), V0.indicator 1 p.1 * (ENNReal.ofReal c' * (ENNReal.ofReal (TruncatedPower r0 a (md (p.2 0))) *
      (Set.pi univ fun _ : Fin m => B0).indicator 1 (Fin.tail p.2))) ∂(ν.prod (Measure.pi fun _ => μ)) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun p => ?_) hfin
    by_cases h1 : p.1 ∈ V0
    swap
    · simp [indicator_of_notMem h1]
    by_cases h2 : Fin.tail p.2 ∈ (Set.pi univ fun _ : Fin m => B0)
    swap
    · simp [indicator_of_notMem h2]
    by_cases h3 : md (p.2 0) < r0
    swap
    · simp [TruncatedPower, if_neg h3]
    by_cases h4 : p.2 0 = 0
    · have : TruncatedPower r0 a (md (p.2 0)) = 0 := by
        have e : md (p.2 0) = 0 := by rw [h4]; unfold md; simp [(dpos (𝕜 := 𝕜)).ne']
        unfold TruncatedPower; rw [e, if_pos hr, Real.zero_rpow (by linarith)]
      simp [this]
    rw [indicator_of_mem h1, indicator_of_mem h2]
    simp only [Pi.one_apply, one_mul, mul_one]
    rw [← ENNReal.ofReal_mul hc'.le, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : TruncatedPower r0 a (md (p.2 0)) = md (p.2 0) ^ a := by unfold TruncatedPower; rw [if_pos h3]
    rw [e]
    exact hlow p.1 (hV0 h1) p.2 (fun i => hB0 (h2 i (mem_univ i))) h4 h3
  rw [lintegral_prod_mul (measurable_one.indicator hVo.measurableSet).aemeasurable (hg.const_mul _).aemeasurable,
    lintegral_indicator_one hVo.measurableSet, lintegral_const_mul _ hg, box μ m _ hφ B0 hBo.measurableSet, div μ r0 a hr ha1] at key
  have n1 : ν V0 ≠ 0 := nu_pos' hν (hVo.mem_nhds h1V)
  have n2 : μ B0 ^ m ≠ 0 := pow_ne_zero _ (hBo.measure_pos μ ⟨1, h1B⟩).ne'
  have n3 : ENNReal.ofReal c' ≠ 0 := by simpa using hc'
  rw [ENNReal.top_mul n2, ENNReal.mul_top n3, ENNReal.mul_top n1] at key
  exact lt_irrefl _ key

end GeneralLinearForms.Proofs₂.HeightLowerBound
