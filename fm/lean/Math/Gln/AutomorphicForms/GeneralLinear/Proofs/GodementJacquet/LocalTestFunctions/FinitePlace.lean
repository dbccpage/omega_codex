import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.LocalMeasures
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.HaarMeasure.Scaling

open NumberField IsDedekindDomain Filter MeasureTheory
open scoped ENNReal NNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.LocalTestFunctionsFinitePlace
open RamanujanSelberg GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions

variable {k : Type} [Field k] [NumberField k]

theorem one_lt_q' (v : Pl k) : 1 < q v := by
  unfold q; exact_mod_cast HeightOneSpectrum.one_lt_absNorm v

theorem integ (hB : AdeleComponentProperties k) (v : Pl k) (hq : 1 < q v) [LocallyCompactSpace (kv v)] (μ : Measure (kv v))
    [μ.IsAddHaarMeasure] [μ.Regular] : Integrable (fun t : kv v => ((1 + ‖t‖) ^ 2)⁻¹) μ := by
  set O : Set (kv v) := {x | ‖x‖ ≤ 1} with hOdef
  set S : ℕ → Set (kv v) := fun m => {x | ‖x‖ ≤ q v ^ m} with hSdef
  have hq0 : 0 < q v := by linarith
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.unif_exists v
  have hn := GeneralLinearForms.Proofs₂.NeighbourhoodVolumeLowerBound.norm_unif hB v hq ϖ hϖ
  have hO : μ O < ⊤ := (GeneralLinearForms.Proofs₂.SphericalMeasureScaling.O_cpt hB v).measure_lt_top
  have hmeasO : MeasurableSet O := (isClosed_le continuous_norm continuous_const).measurableSet
  have hmeasS : ∀ m, MeasurableSet (S m) := fun m => (isClosed_le continuous_norm continuous_const).measurableSet
  have hSm : ∀ m : ℕ, μ (S m) = ENNReal.ofReal (q v ^ m) * μ O := by
    intro m
    have hc : ‖(ϖ ^ m).val‖ = (q v ^ m)⁻¹ := by
      rw [Units.val_pow_eq_pow_val, norm_pow, hn, inv_pow]
    have e : μ.map (fun x => (ϖ ^ m).val * x) O = (ENNReal.ofReal ‖(ϖ ^ m).val‖⁻¹ • μ) O := by
      rw [GeneralLinearForms.Proofs₂.SphericalMeasureScaling.scal hB v hq μ (ϖ ^ m)]
    rw [Measure.map_apply (by fun_prop : Continuous fun x : kv v => (ϖ ^ m).val * x).measurable hmeasO,
      Measure.smul_apply, smul_eq_mul, hc, inv_inv] at e
    have hpre : (fun x => (ϖ ^ m).val * x) ⁻¹' O = S m := by
      ext x
      simp only [Set.mem_preimage, hOdef, hSdef, Set.mem_ofPred_eq, norm_mul, hc]
      rw [inv_mul_le_iff₀ (by positivity), mul_one]
    rwa [hpre] at e
  set r : ℝ≥0∞ := ENNReal.ofReal (q v)⁻¹ with hr
  have hpt : ∀ t : kv v, ENNReal.ofReal (((1 + ‖t‖) ^ 2)⁻¹) ≤
      O.indicator (1 : kv v → ℝ≥0∞) t + ∑' j : ℕ, r ^ (2 * j) * (S (j + 1)).indicator (1 : kv v → ℝ≥0∞) t := by
    intro t
    by_cases ht : ‖t‖ ≤ 1
    · have h1 : ((1 + ‖t‖) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg t]))
      have hm : t ∈ O := ht
      calc ENNReal.ofReal (((1 + ‖t‖) ^ 2)⁻¹) ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal h1
        _ = O.indicator (1 : kv v → ℝ≥0∞) t := by rw [Set.indicator_of_mem hm, Pi.one_apply, ENNReal.ofReal_one]
        _ ≤ _ := le_self_add
    · push Not at ht
      obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near ht.le hq
      refine le_trans ?_ (le_add_left (ENNReal.le_tsum j))
      have hmem : t ∈ S (j + 1) := hj2.le
      rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, hr, ← ENNReal.ofReal_pow (inv_nonneg.2 hq0.le)]
      apply ENNReal.ofReal_le_ofReal
      have e : (q v)⁻¹ ^ (2 * j) = ((q v ^ j) ^ 2)⁻¹ := by rw [inv_pow, ← pow_mul, mul_comm]
      rw [e]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg t]) 2)
  have hterm : ∀ j : ℕ, r ^ (2 * j) * μ (S (j + 1)) = (ENNReal.ofReal (q v) * μ O) * r ^ j := by
    intro j
    have e1 : r ^ (2 * j) * ENNReal.ofReal (q v ^ (j + 1)) = ENNReal.ofReal (q v) * r ^ j := by
      have e0 : (q v)⁻¹ ^ (2 * j) * q v ^ (j + 1) = q v * (q v)⁻¹ ^ j := by
        have hx : q v ^ j ≠ 0 := pow_ne_zero _ hq0.ne'
        rw [show 2 * j = j * 2 by ring, pow_mul, inv_pow, pow_succ]
        field_simp
        ring
      rw [hr, ← ENNReal.ofReal_pow (inv_nonneg.2 hq0.le), ← ENNReal.ofReal_mul (by positivity), e0,
        ENNReal.ofReal_mul hq0.le, ENNReal.ofReal_pow (inv_nonneg.2 hq0.le)]
    rw [hSm, ← mul_assoc, e1]; ring
  have hr1 : r < 1 := ENNReal.ofReal_lt_one.2 (inv_lt_one_of_one_lt₀ hq)
  have hcont : Continuous fun t : kv v => ((1 + ‖t‖) ^ 2)⁻¹ :=
    Continuous.inv₀ (by fun_prop) (fun t => by positivity)
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun t => by positivity)]
  calc ∫⁻ t, ENNReal.ofReal (((1 + ‖t‖) ^ 2)⁻¹) ∂μ
      ≤ ∫⁻ t, (O.indicator (1 : kv v → ℝ≥0∞) t + ∑' j : ℕ, r ^ (2 * j) * (S (j + 1)).indicator (1 : kv v → ℝ≥0∞) t) ∂μ :=
        lintegral_mono hpt
    _ = μ O + ∑' j : ℕ, r ^ (2 * j) * μ (S (j + 1)) := by
        rw [lintegral_add_left (measurable_one.indicator hmeasO), lintegral_indicator_one hmeasO,
          lintegral_tsum (fun j => ((measurable_one.indicator (hmeasS _)).const_mul _).aemeasurable)]
        congr 1; congr 1; ext j
        rw [lintegral_const_mul _ (measurable_one.indicator (hmeasS _)), lintegral_indicator_one (hmeasS _)]
    _ = μ O + (ENNReal.ofReal (q v) * μ O) * (1 - r)⁻¹ := by
        rw [tsum_congr hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨hO, ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hO)
        (ENNReal.inv_lt_top.2 (tsub_pos_of_lt hr1))⟩

theorem main : GeneralLinearForms.ConverseTheoremPreliminaries.St_base → GeneralLinearForms.ConverseTheoremPreliminaries.St_sim → GeneralLinearForms.GodementJacquet.AdicCompletionProperMeasure := by
  intro hb _ k _ _ v
  have hB : AdeleComponentProperties k := hb.bas k
  have hq : 1 < q v := one_lt_q' v
  have hP : ProperSpace (v.adicCompletion k) := GeneralLinearForms.Proofs₂.SphericalMeasureScaling.proper hB v hq
  have hL : LocallyCompactSpace (v.adicCompletion k) := GeneralLinearForms.Proofs₂.SphericalMeasureScaling.lc hB v
  have hS : SecondCountableTopology (v.adicCompletion k) := GeneralLinearForms.Proofs₂.AdeleRingTopology.secondCountable_adicCompletion v
  refine ⟨hP, ⟨Measure.addHaar, inferInstance⟩, fun μ hμ => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.unif_exists v
    let _ : NontriviallyNormedField (kv v) :=
      { (inferInstance : NormedField (kv v)) with
        non_trivial := ⟨ϖ⁻¹.val, by
          rw [Units.val_inv_eq_inv_val, norm_inv, GeneralLinearForms.Proofs₂.NeighbourhoodVolumeLowerBound.norm_unif hB v hq ϖ hϖ, inv_inv]; exact hq⟩ }
    have : NullSingletonClass μ := inferInstance
    exact measure_singleton 0
  · intro a ha
    simpa using GeneralLinearForms.Proofs₂.SphericalMeasureScaling.scal hB v hq μ (Units.mk0 a ha)
  · exact integ hB v hq μ

end GeneralLinearForms.GodementJacquet.LocalTestFunctionsFinitePlace
