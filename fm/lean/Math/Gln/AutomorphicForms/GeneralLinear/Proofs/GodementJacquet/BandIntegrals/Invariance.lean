import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BandIntegrals.PeriodicMeasures

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BandIntegralInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem scalar_diagonal_mul_comm₂ {A : Type} [CommRing A] {n : ℕ} (t : Aˣ) (g : GL (Fin n) A) : blockScalarDiagonal n t * g = g * blockScalarDiagonal n t := by
  have hf : ((blockScalarDiagonal n t : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) = diagonal fun _ => (t : A) := by
    simp only [blockScalarDiagonal]; congr 1; funext a; exact if_pos a.isLt
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, hf]
  ext a b; simp [diagonal_mul, mul_diagonal, mul_comm]

section grp
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem measurableSet_logNormDet_mem_Ico (hO : OmApi k n) (w : ℝ) : MeasurableSet {g : G k n | lnd g ∈ Set.Ico 0 w} :=
  hO.lnd.1.measurable measurableSet_Ico

theorem lintegral_band_eq (hO : OmApi k n) (w : ℝ) (f : G k n → ℝ≥0∞) :
    ∫⁻ g, f g ∂mb k n w = ∫⁻ g, ch w (lnd g) * f g ∂qm k n n := by
  rw [mb, ← lintegral_indicator (measurableSet_logNormDet_mem_Ico hO w)]
  refine lintegral_congr fun g => ?_
  by_cases h : lnd g ∈ Set.Ico 0 w
  · rw [Set.indicator_of_mem (show g ∈ {g : G k n | lnd g ∈ Set.Ico 0 w} from h), ch, Set.indicator_of_mem h,
      Pi.one_apply, one_mul]
  · rw [Set.indicator_of_notMem (show g ∉ {g : G k n | lnd g ∈ Set.Ico 0 w} from h), ch, Set.indicator_of_notMem h,
      zero_mul]

theorem logNormDet_transposeInv (hO : OmApi k n) (hW : ConverseTheoremPreliminaries.InverseTransposeLongWeylRules) (g : G k n) : lnd (transposeInverse₃ g) = -lnd g := by
  have h0 : lnd (1 : G k n) = 0 := by
    have := hO.lnd.2.2 1; rwa [map_one] at this
  have hd : lnd (transposeInverse₃ g * g) = lnd (1 : G k n) := by
    unfold lnd; rw [map_mul, ((hW (Ad k) n).1 g g).2.2, inv_mul_cancel, map_one]
  rw [hO.lnd.2.1, h0] at hd; linarith

theorem shift (hO : OmApi k n) (hR : St_right) {z : (Ad k)ˣ} {w : ℝ} (hz : lnd (blockScalarDiagonal n z : G k n) = -w)
    (f : G k n → ℝ≥0∞) (hf : Measurable f) (hQ : IsInvariantRationalUnipotentFromRow n f) (hfz : ∀ g, f (blockScalarDiagonal n z * g) = f g)
    (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ g, φ (lnd g - w) * f g ∂qm k n n = ∫⁻ g, φ (lnd g) * f g ∂qm k n n := by
  have hm : Measurable fun g : G k n => φ (lnd g) * f g := (hφ.comp hO.lnd.1.measurable).mul hf
  have hQ' : IsInvariantRationalUnipotentFromRow n fun g : G k n => φ (lnd g) * f g := by
    intro γ g hγ; simp only [hO.lnd.2.1, hO.lnd.2.2, zero_add, hQ γ g hγ]
  have := (hR k n n _ hm hQ').1 (blockScalarDiagonal n z)
  rw [← this]
  refine lintegral_congr fun g => ?_
  rw [← scalar_diagonal_mul_comm₂ z g, hfz, hO.lnd.2.1, hz, neg_add_eq_sub]

theorem right (hO : OmApi k n) (hR : St_right) {z : (Ad k)ˣ} {w : ℝ} (hz : lnd (blockScalarDiagonal n z : G k n) = -w) (hw : 0 < w)
    (f : G k n → ℝ≥0∞) (hf : Measurable f) (hQ : IsInvariantRationalUnipotentFromRow n f) (hfz : ∀ g, f (blockScalarDiagonal n z * g) = f g) (y : G k n) :
    ∫⁻ g, f (g * y) ∂mb k n w = ∫⁻ g, f g ∂mb k n w := by
  rw [lintegral_band_eq hO, lintegral_band_eq hO]
  have hm : Measurable fun g : G k n => ch w (lnd g - lnd y) * f g :=
    ((measurable_bandWeight w).comp (hO.lnd.1.measurable.sub_const _)).mul hf
  have hQ' : IsInvariantRationalUnipotentFromRow n fun g : G k n => ch w (lnd g - lnd y) * f g := by
    intro γ g hγ; simp only [hO.lnd.2.1, hO.lnd.2.2, zero_add, hQ γ g hγ]
  have h1 := (hR k n n _ hm hQ').1 y
  have h2 : ∫⁻ g, ch w (lnd g) * f (g * y) ∂qm k n n = ∫⁻ g, ch w (lnd g - lnd y) * f g ∂qm k n n := by
    rw [← h1]; refine lintegral_congr fun g => ?_; rw [hO.lnd.2.1, add_sub_cancel_right]
  rw [h2]
  exact per (qm k n n) lnd f hw hO.lnd.1.measurable hf (shift hO hR hz f hf hQ hfz) (fun t => ch w (t - lnd y)) (ch w)
    ((measurable_bandWeight w).comp (measurable_sub_const _)) (measurable_bandWeight w) fun t => by
      simp only [add_sub_right_comm]; rw [tsum_bandWeight_eq_one hw, tsum_bandWeight_eq_one hw]

theorem lintegral_comp_tinv_band (hO : OmApi k n) (hW : ConverseTheoremPreliminaries.InverseTransposeLongWeylRules) (hR : St_right) {z : (Ad k)ˣ} {w : ℝ}
    (hz : lnd (blockScalarDiagonal n z : G k n) = -w) (hw : 0 < w)
    (f : G k n → ℝ≥0∞) (hf : Measurable f) (hQ : IsInvariantRationalUnipotentFromRow n f) (hfz : ∀ g, f (blockScalarDiagonal n z * g) = f g) :
    ∫⁻ g, f (transposeInverse₃ g) ∂mb k n w = ∫⁻ g, f g ∂mb k n w := by
  rw [lintegral_band_eq hO, lintegral_band_eq hO]
  have hm : Measurable fun g : G k n => ch w (-lnd g) * f g :=
    ((measurable_bandWeight w).comp hO.lnd.1.measurable.neg).mul hf
  have hQ' : IsInvariantRationalUnipotentFromRow n fun g : G k n => ch w (-lnd g) * f g := by
    intro γ g hγ; simp only [hO.lnd.2.1, hO.lnd.2.2, zero_add, hQ γ g hγ]
  have h1 := (hR k n n _ hm hQ').2 le_rfl
  have h2 : ∫⁻ g, ch w (lnd g) * f (transposeInverse₃ g) ∂qm k n n = ∫⁻ g, ch w (-lnd g) * f g ∂qm k n n := by
    rw [← h1]; refine lintegral_congr fun g => ?_; rw [logNormDet_transposeInv hO hW, neg_neg]
  rw [h2]
  exact per (qm k n n) lnd f hw hO.lnd.1.measurable hf (shift hO hR hz f hf hQ hfz) (fun t => ch w (-t)) (ch w)
    ((measurable_bandWeight w).comp measurable_neg) (measurable_bandWeight w) fun t => by
      rw [tsum_bandWeight_aux hw, tsum_bandWeight_eq_one hw]

end grp

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → ConverseTheoremPreliminaries.SliceMeasureIntegration → BandVolumeFinite := by
  intro hB hW hZ k _ _ _ n hn
  have hO : OmApi k n := hB.om k n
  refine ⟨fun a b => ?_, fun z w F hw hz hF hQ hFz => ⟨fun y => ?_, ?_⟩⟩
  · have hfin := (hZ k n hn).1
    have h := ((hZ k n hn).2 (fun _ => (1 : ℝ≥0∞)) measurable_const (fun _ _ _ => rfl)).2 a b
    simp only [lintegral_const, one_mul, Measure.restrict_apply_univ] at h
    rw [← h]
    exact ENNReal.mul_lt_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) (measure_lt_top _ _)
  · have := (hB.trans (G k n) (G k n) (mb k n w) (mb k n w) (fun g => F (g * y)) F 1 one_pos
      (hF.comp (continuous_mul_const y).measurable) hF (fun h hh _ => by
        rw [ENNReal.ofReal_one, one_mul]
        exact right hO hB.right hz hw (h ∘ F) (hh.comp hF) (fun γ g hγ => by simp only [Function.comp, hQ γ g hγ])
          (fun g => by simp only [Function.comp, hFz]) y)).2
    rw [this, Complex.ofReal_one, one_mul]
  · have := (hB.trans (G k n) (G k n) (mb k n w) (mb k n w) (fun g => F (transposeInverse₃ g)) F 1 one_pos
      (hF.comp (hB.unimodular₂ k n).2.1.measurable) hF (fun h hh _ => by
        rw [ENNReal.ofReal_one, one_mul]
        exact lintegral_comp_tinv_band hO hW hB.right hz hw (h ∘ F) (hh.comp hF) (fun γ g hγ => by simp only [Function.comp, hQ γ g hγ])
          (fun g => by simp only [Function.comp, hFz]))).2
    rw [this, Complex.ofReal_one, one_mul]

end GeneralLinearForms.GodementJacquet.BandIntegralInvariance
