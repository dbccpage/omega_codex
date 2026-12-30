import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.DeterminantSlices.PeriodTranslation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DeterminantSlices
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem per_pos (hl : IdeleLogNormProperties k) (ho : OmApi k n) (hm : MatApi (Ad k) n) (hm' : MatApi k n) (hq : ReductionTheoryDef4)
    (hn : 0 < n) (u C : ℝ) (F : G k n → ℂ) (hi : IsInvariantRationalUnipotentFromRow n F) (hC : ∀ g, ‖F g‖ ≤ C)
    (hfin : qm k n n (lnd ⁻¹' Set.Icc (0 : ℝ) 1) < ⊤)
    (hz : ∀ x g, F (blockScalarDiagonal n (zr k x) * g) = exp (-(n * u * x) * I) * F g) (hc : Continuous F) (h0 : F ≠ 0) :
    0 < (per 0 fun g => F g * conj (F g)).re := by
  have e1 : per 0 (fun g => F g * conj (F g)) = ((∫ g in lnd ⁻¹' Set.Icc (0 : ℝ) 1, ‖F g‖ ^ 2 ∂qm k n n : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, per_eq]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp [DetCharacterTwist₂, mul_conj']
  rw [e1, ofReal_re, setIntegral_pos_iff_support_of_nonneg_ae (f := fun g => ‖F g‖ ^ 2) (Eventually.of_forall fun g => by positivity)
    (Measure.integrableOn_of_bounded (M := C ^ 2) hfin.ne (show Continuous fun g => ‖F g‖ ^ 2 from hc.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun g => by
        rw [norm_pow, norm_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (hC g) 2))]
  obtain ⟨g0, hg0⟩ : ∃ g, F g ≠ 0 := by
    by_contra h; push Not at h; exact h0 (funext h)
  refine lt_of_lt_of_le (pos hq ({g | F g ≠ 0} ∩ lnd ⁻¹' Set.Ioo (0 : ℝ) 1)
    ((isOpen_ne_fun hc continuous_const).inter (isOpen_Ioo.preimage ho.lnd.1))
    ⟨centralRealScalar k n (1 / 2 - lnd g0) * g0, ?_, ?_⟩ (fun γ g => ?_)) (measure_mono ?_)
  · show F (centralRealScalar k n (1 / 2 - lnd g0) * g0) ≠ 0
    rw [centralRealScalar, hz]; exact mul_ne_zero (exp_ne_zero _) hg0
  · show lnd (centralRealScalar k n (1 / 2 - lnd g0) * g0) ∈ Set.Ioo (0 : ℝ) 1
    rw [ho.lnd.2.1, lnd_zz_eq_self hl hm hn]; constructor <;> norm_num
  · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, ho.lnd.2.1, ho.lnd.2.2, zero_add,
      hi γ g (hm'.z0 γ).2.2.2.2.1]
  · rintro g ⟨h1, h2⟩
    exact ⟨by simpa using h1, Set.Ioo_subset_Icc_self h2⟩

theorem main : AdelicAnalysis.AllIdeleLogNormProperties → St_mat → ReductionTheoryDef4 → St_trans → ReductionTheoryDef3 → St_right → St_int → St_sl := by
  intro hl hm hq tr ho hr hint k _ _ _ n hn
  obtain ⟨B, hB0, hB⟩ := fin_vol (k := k) (n := n) hint hn
  have hl := hl k
  have hm' := hm k n
  have hm := hm (Ad k) n
  have ho := ho k n
  have hfin : qm k n n (lnd ⁻¹' Set.Icc (0 : ℝ) 1) < ⊤ := lt_of_le_of_lt hB ENNReal.ofReal_lt_top
  have : SigmaFinite (qm k n n) := (hq k n n).2.1
  refine ⟨B, fun u C F hF hi hC hz => ⟨?_, ?_, per_right hl ho hm hm' tr hr hn u F hF hi hz, fun s hs => ?_,
    per_pos hl ho hm hm' hq hn u C F hi hC hfin hz⟩⟩
  · rw [per_eq, mul_comm]
    refine (norm_setIntegral_le_of_norm_le_const hfin fun g _ => (norm_HH_eq_norm u F g).le.trans (hC g)).trans ?_
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hB0 hB) ((norm_nonneg _).trans (hC 1))
  · exact Measure.integrableOn_of_bounded hfin.ne hF.aestronglyMeasurable (Eventually.of_forall hC)
  · have e : (fun g : G k n => F g * exp (s * lnd g)) = fun g => DetCharacterTwist₂ u F g * exp ((s - u * I) * lnd g) := by
      funext g
      rw [DetCharacterTwist₂, mul_assoc, ← exp_add]
      congr 2
      ring
    have := expo (qm k n n) lnd (measurable_logNormDet₂ ho) (fun (γ : GL (Fin n) k) g => rat γ * g) (fun t g => centralRealScalar k n t * g)
      (fun γ g => by rw [ho.lnd.2.1, ho.lnd.2.2, zero_add]) (fun t g => by rw [ho.lnd.2.1, lnd_zz_eq_self hl hm hn, add_comm])
      (fun t f hf h => lintegral_central_mul_invariant hr t f hf h) tr (DetCharacterTwist₂ u F) (measurable_detCharacterTwist ho u F hF) C (fun g => (norm_HH_eq_norm u F g).le.trans (hC g))
      (HH_rat_mul_of_InvQ ho hm' u F hi) (HH_zz_mul_of_central_equivariance hl ho hm hn u F hz) hfin (s - u * I) (by simpa using hs)
    rw [e, per_eq]
    exact this

end GeneralLinearForms.Proofs₂.DeterminantSlices
