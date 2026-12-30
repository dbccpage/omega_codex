import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.TestIntegral.NeighbourhoodMeasure
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.RowReduction.ChangeOfVariables
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Characters.RadialIntegrand

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeightLowerBound
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.SymmetricFunctions GeneralLinearForms.Proofs₂.ParameterTestIntegral GeneralLinearForms.Proofs₂.CharacterPolarCoordinates

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

def TruncatedPower (r0 a r : ℝ) : ℝ := if r < r0 then r ^ a else 0

lemma Hf_nn (r0 a r : ℝ) (hr : 0 ≤ r) : 0 ≤ TruncatedPower r0 a r := by
  unfold TruncatedPower; split_ifs
  · exact Real.rpow_nonneg hr _
  · exact le_rfl

lemma Hf_meas (r0 a : ℝ) : Measurable (TruncatedPower r0 a) := by
  unfold TruncatedPower
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) (measurable_id.pow_const a) measurable_const

lemma continuous_local_modulus : Continuous (md : 𝕜 → ℝ) := by unfold md; exact continuous_norm.pow _

lemma modulus_nonneg₄ (t : 𝕜) : 0 ≤ md t := by unfold md; positivity

lemma div (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (r0 a : ℝ) (h0 : 0 < r0) (ha : a ≤ -1) :
    ∫⁻ t : 𝕜, ENNReal.ofReal (TruncatedPower r0 a (md t)) ∂μ = ⊤ := by
  by_contra hne
  have hi : Integrable (fun t : 𝕜 => TruncatedPower r0 a (md t)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable ((Hf_meas r0 a).comp continuous_local_modulus.measurable).aestronglyMeasurable
      (Eventually.of_forall fun t => Hf_nn r0 a _ (modulus_nonneg₄ t))).1 hne
  have h1 := (integrable_fun_norm_addHaar μ (f := fun y => TruncatedPower r0 a (y ^ dd 𝕜))).1 hi
  have hp : (dd 𝕜 : ℝ) ≠ 0 := by exact_mod_cast (dpos (𝕜 := 𝕜)).ne'
  have h2 : IntegrableOn (TruncatedPower r0 a) (Ioi 0) := by
    refine (integrableOn_Ioi_comp_rpow_iff' (TruncatedPower r0 a) hp).1 ?_
    refine h1.congr_fun (fun y _ => ?_) measurableSet_Ioi
    have e1 : ((dd 𝕜 : ℝ) - 1) = ((dd 𝕜 - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (dpos (𝕜 := 𝕜))]; simp
    show y ^ (dd 𝕜 - 1) • TruncatedPower r0 a (y ^ dd 𝕜) = y ^ ((dd 𝕜 : ℝ) - 1) • TruncatedPower r0 a (y ^ (dd 𝕜 : ℝ))
    rw [e1, Real.rpow_natCast, Real.rpow_natCast]
  have h3 : IntegrableOn (fun r : ℝ => r ^ a) (Ioo 0 r0) := by
    refine (h2.mono_set Ioo_subset_Ioi_self).congr_fun (fun y hy => ?_) measurableSet_Ioo
    unfold TruncatedPower; rw [if_pos hy.2]
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff h0).1 h3
  linarith

lemma unitary_inv {r : ℕ} (o : GL (Fin r) 𝕜) (h : IsUnitaryGL o) : IsUnitaryGL o⁻¹ := by
  unfold IsUnitaryGL at h ⊢
  have e : (o⁻¹).val = o.val.conjTranspose := by
    have h2 : (o⁻¹).val * o.val = 1 := by rw [← Units.val_mul]; simp
    calc (o⁻¹).val = (o⁻¹).val * (o.val * o.val.conjTranspose) := by rw [h, mul_one]
      _ = o.val.conjTranspose := by rw [← mul_assoc, h2, one_mul]
  rw [e, conjTranspose_conjTranspose]
  exact mul_eq_one_comm.1 h

theorem nu_pos' {r : ℕ} {ν : Measure (GL (Fin r) 𝕜)} (hν : NuK ν) {V : Set (GL (Fin r) 𝕜)} (hV : V ∈ 𝓝 1) : ν V ≠ 0 := by
  obtain ⟨hp, hae, hinv⟩ := hν
  obtain ⟨V₀, hV₀, ho, h1⟩ := mem_nhds_iff.1 hV
  intro hz0
  have h0 : ν V₀ = 0 := measure_mono_null hV₀ hz0
  have hz : ν {o : GL (Fin r) 𝕜 | IsUnitaryGL o} = 0 := by
    refine measure_null_of_locally_null _ fun κ hκ => ?_
    have hc : Continuous fun x : GL (Fin r) 𝕜 => κ⁻¹ * x := continuous_const.mul continuous_id
    refine ⟨(fun x => κ⁻¹ * x) ⁻¹' V₀, mem_nhdsWithin_of_mem_nhds ((ho.preimage hc).mem_nhds (by simpa using h1)), ?_⟩
    rw [← Measure.map_apply hc.measurable ho.measurableSet, (hinv κ⁻¹ (unitary_inv κ hκ)).1, h0]
  have h2 : ν {o : GL (Fin r) 𝕜 | IsUnitaryGL o}ᶜ = 0 := hae
  have h3 : ν Set.univ = 1 := measure_univ
  rw [← Set.union_compl_self {o : GL (Fin r) 𝕜 | IsUnitaryGL o}] at h3
  have := measure_union_le (μ := ν) {o : GL (Fin r) 𝕜 | IsUnitaryGL o} {o : GL (Fin r) 𝕜 | IsUnitaryGL o}ᶜ
  rw [h3, hz, h2] at this
  simp at this

lemma box (μ : Measure 𝕜) [SigmaFinite μ] (m : ℕ) (φ : 𝕜 → ℝ≥0∞) (hφ : Measurable φ) (B : Set 𝕜) (hB : MeasurableSet B) :
    ∫⁻ z : Fin (m + 1) → 𝕜, φ (z 0) * (Set.pi univ fun _ : Fin m => B).indicator 1 (Fin.tail z) ∂(Measure.pi fun _ => μ)
      = (∫⁻ t, φ t ∂μ) * μ B ^ m := by
  have hT : MeasurableSet (Set.pi univ fun _ : Fin m => B) := MeasurableSet.univ_pi fun _ => hB
  have ht : Measurable (Fin.tail : (Fin (m + 1) → 𝕜) → Fin m → 𝕜) := measurable_pi_lambda fun i => measurable_pi_apply _
  rw [GeneralLinearForms.Proofs₂.RowReductionRightSide.lintegral_pi_succ_eq_cons μ m (fun z => φ (z 0) * (Set.pi univ fun _ : Fin m => B).indicator 1 (Fin.tail z)) ((hφ.comp (measurable_pi_apply 0)).mul ((measurable_one.indicator hT).comp ht))]
  simp only [Fin.cons_zero, Fin.tail_cons]
  have : ∀ t, ∫⁻ c, φ t * (Set.pi univ fun _ : Fin m => B).indicator 1 c ∂(Measure.pi fun _ : Fin m => μ) = φ t * μ B ^ m := by
    intro t
    rw [lintegral_const_mul _ (measurable_one.indicator hT), lintegral_indicator_one hT, Measure.pi_pi]
    simp
  simp_rw [this]
  rw [lintegral_mul_const _ hφ]

end GeneralLinearForms.Proofs₂.HeightLowerBound
