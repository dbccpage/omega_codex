import Gln.AutomorphicForms.GeneralLinear.LocalSphericalIntegrals.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.LocallyCompact
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.NeighbourhoodVolume.FinitePlaceNets

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalMeasureScaling
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions

theorem mp_of {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure] (L : G ≃+ G)
    (h1 : Continuous L) (h2 : Continuous L.symm) (B : Set G) (hB : MeasurableSet B) (hμ : μ B = 1) (hL : L ⁻¹' B = B) :
    MeasurePreserving L μ μ := by
  refine ⟨h1.measurable, ?_⟩
  have : (μ.map L).IsAddHaarMeasure := L.isAddHaarMeasure_map μ h1 h2
  have e := Measure.isAddLeftInvariant_eq_smul (μ.map L) μ
  have e1 : (μ.map L) B = 1 := by rw [Measure.map_apply h1.measurable hB, hL, hμ]
  rw [e, Measure.smul_apply, hμ] at e1
  rw [e]
  have e2 : ((μ.map L).addHaarScalarFactor μ : ℝ≥0∞) = 1 := by simpa using e1
  have e3 : (μ.map L).addHaarScalarFactor μ = 1 := by exact_mod_cast e2
  rw [e3, one_smul]

variable {k : Type} [Field k] [NumberField k] (hB : AdeleComponentProperties k) (v : Pl k)
include hB

theorem O_eq : {x : kv v | ‖x‖ ≤ 1} = (v.adicCompletionIntegers k : Set (kv v)) := Set.ext fun x => (hB.nrm v x).1

theorem O_cpt : IsCompact {x : kv v | ‖x‖ ≤ 1} := by
  rw [O_eq hB]; exact isCompact_iff_compactSpace.2 (GeneralLinearForms.Proofs₂.AdeleRingTopology.cO v)

theorem O_open : IsOpen {x : kv v | ‖x‖ ≤ 1} := by
  rw [O_eq hB]; exact GeneralLinearForms.Proofs₂.AdeleRingTopology.hop v

theorem lc : LocallyCompactSpace (kv v) :=
  (O_cpt hB v).locallyCompactSpace_of_mem_nhds_of_addGroup (x := 0) ((O_open hB v).mem_nhds (by simp))

theorem proper (hq : 1 < q v) : ProperSpace (kv v) := by
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.unif_exists v
  let : NontriviallyNormedField (kv v) :=
    { (inferInstance : NormedField (kv v)) with
      non_trivial := ⟨ϖ⁻¹.val, by
        rw [Units.val_inv_eq_inv_val, norm_inv, GeneralLinearForms.Proofs₂.NeighbourhoodVolumeLowerBound.norm_unif hB v hq ϖ hϖ, inv_inv]; exact hq⟩ }
  have := lc hB v
  exact ProperSpace.of_locallyCompactSpace (kv v)

theorem valuation_units_eq_exp_neg_order (c : (kv v)ˣ) : Valued.v c.val = WithZero.exp (-od c.val) := by
  have a3 : Valued.v c.val ≠ 0 := (Valuation.ne_zero_iff _).2 c.ne_zero
  rw [od, neg_neg, WithZero.exp_log a3]

theorem norm_eq_zpow_neg_order₃ (c : (kv v)ˣ) : ‖c.val‖ = q v ^ (-od c.val) := ((hB.nrm v c.val).2.1 _).1 (valuation_units_eq_exp_neg_order hB v c)

theorem order_uniformiser₂ (c : (kv v)ˣ) (h : Unif v c) : od c.val = 1 := by
  have h' : Valued.v c.val = WithZero.exp (-1 : ℤ) := h
  rw [od, h', WithZero.log_exp, neg_neg]

theorem order_mul_units (c c' : (kv v)ˣ) : od (c * c').val = od c.val + od c'.val := by
  have a3 : Valued.v c.val ≠ 0 := (Valuation.ne_zero_iff _).2 c.ne_zero
  have a4 : Valued.v c'.val ≠ 0 := (Valuation.ne_zero_iff _).2 c'.ne_zero
  rw [od, od, od, Units.val_mul, map_mul, WithZero.log_mul a3 a4]; ring

theorem ex_mu : ∃ μ : Measure (kv v), μ.IsAddHaarMeasure ∧ μ {x | ‖x‖ ≤ 1} = 1 := by
  have := lc hB v
  let μ0 : Measure (kv v) := Measure.addHaar
  have h0 : μ0 {x | ‖x‖ ≤ 1} ≠ 0 := ((O_open hB v).measure_pos μ0 ⟨0, by simp⟩).ne'
  have h1 : μ0 {x | ‖x‖ ≤ 1} ≠ ∞ := (O_cpt hB v).measure_lt_top.ne
  refine ⟨(μ0 {x | ‖x‖ ≤ 1})⁻¹ • μ0, Measure.IsAddHaarMeasure.smul _ (ENNReal.inv_ne_zero.2 h1) (ENNReal.inv_ne_top.2 h0), ?_⟩
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 h1]

theorem mu_spec : (normalizedLocalHaarMeasure v).IsAddHaarMeasure ∧ normalizedLocalHaarMeasure v {x | ‖x‖ ≤ 1} = 1 :=
  Classical.epsilon_spec (p := fun μ : Measure (kv v) => μ.IsAddHaarMeasure ∧ μ {x | ‖x‖ ≤ 1} = 1) (ex_mu hB v)

theorem pres (hq : 1 < q v) (ι : Type) [Fintype ι] (L : (ι → kv v) ≃+ (ι → kv v)) (h1 : Continuous L) (h2 : Continuous L.symm)
    (h : ∀ x, ‖L x‖ ≤ 1 ↔ ‖x‖ ≤ 1) : MeasurePreserving L (localProductMeasure v ι) (localProductMeasure v ι) := by
  have := lc hB v
  have := GeneralLinearForms.Proofs₂.AdeleRingTopology.secondCountable_adicCompletion v
  have := (mu_spec hB v).1
  have : (localProductMeasure v ι).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have hs : {x : ι → kv v | ‖x‖ ≤ 1} = Set.univ.pi fun _ => {x : kv v | ‖x‖ ≤ 1} := by
    ext x; simp [pi_norm_le_iff_of_nonneg]
  refine mp_of (localProductMeasure v ι) L h1 h2 {x | ‖x‖ ≤ 1} (isClosed_le continuous_norm continuous_const).measurableSet ?_ ?_
  · rw [hs, localProductMeasure, Measure.pi_pi, Finset.prod_congr rfl (fun _ _ => (mu_spec hB v).2), Finset.prod_const_one]
  · ext x; exact h x

end GeneralLinearForms.Proofs₂.SphericalMeasureScaling
