import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.CuspFormCompleteness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionSelfAdjoint
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

open Measure in
theorem inv_of_right {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] [LocallyCompactSpace H] (μ : Measure H) [μ.IsHaarMeasure]
    [μ.Regular] [μ.IsMulRightInvariant] : μ.IsInvInvariant := by
  constructor
  let c : ℝ≥0∞ := haarScalarFactor μ.inv μ
  have hc : μ.inv = c • μ := isMulLeftInvariant_eq_smul_of_regular μ.inv μ
  have h2 : map Inv.inv (map Inv.inv μ) = c ^ 2 • μ := by
    rw [← inv_def μ, hc, Measure.map_smul (hf := continuous_inv.measurable.aemeasurable), ← inv_def μ, hc, smul_smul, pow_two]
  have μeq : μ = c ^ 2 • μ := by
    rw [map_map continuous_inv.measurable continuous_inv.measurable] at h2
    simpa only [inv_involutive, Function.Involutive.comp_self, Measure.map_id] using h2
  have K : TopologicalSpace.PositiveCompacts H := Classical.arbitrary _
  have h3 : c ^ 2 * μ K = 1 ^ 2 * μ K := by
    conv_rhs => rw [μeq]
    simp
  have h4 : c ^ 2 = 1 ^ 2 :=
    (ENNReal.mul_left_inj (measure_pos_of_nonempty_interior _ K.interior_nonempty).ne'
          K.isCompact.measure_lt_top.ne).1 h3
  have h5 : c = 1 := (ENNReal.pow_right_strictMono two_ne_zero).injective h4
  rw [hc, h5, one_smul]

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

theorem trL (hs : SliceMeasureIntegration) (hm : 0 < m) (f : G k m → ℝ≥0∞) (hf : Measurable f) (hq : IsInvariantRationalUnipotentFromRow m f)
    (hz : ∀ x g, f (blockScalarDiagonal m (zr k x) * g) = f g) (y : G k m) :
    ∫⁻ g, f (g * y) ∂mu0 k m = ∫⁻ g, f g ∂mu0 k m :=
  ((((hs k m hm).2 f hf hq).1 hz).2 y)

theorem tr (hb : St_base) (hs : SliceMeasureIntegration) (hm : 0 < m) (H : G k m → ℂ) (hH : Measurable H)
    (hq : IsInvariantRationalUnipotentFromRow m H) (hz : IsPositiveScalarInvariant H) (y : G k m) :
    (Integrable (fun g => H (g * y)) (mu0 k m) ↔ Integrable H (mu0 k m)) ∧
      ∫ g, H (g * y) ∂mu0 k m = ∫ g, H g ∂mu0 k m := by
  have key : ∀ h : ℂ → ℝ≥0∞, Measurable h → h 0 = 0 →
      ∫⁻ g, h (H (g * y)) ∂mu0 k m = ENNReal.ofReal 1 * ∫⁻ g, h (H g) ∂mu0 k m := fun h hh _ => by
    rw [ENNReal.ofReal_one, one_mul]
    exact trL hs hm (fun g => h (H g)) (hh.comp hH) (fun γ g hγ => by simp only [hq γ g hγ])
      (fun x g => by simp only [hz x g]) y
  obtain ⟨e1, e2⟩ := hb.trans _ _ (mu0 k m) (mu0 k m) (fun g => H (g * y)) H 1 one_pos
    (hH.comp (measurable_mul_const y)) hH key
  refine ⟨e1, ?_⟩
  rw [e2]
  simp

theorem eq_zero_of_integral_norm_sq_eq_zero (hsl : ReductionTheory.St_sl) (hm : 0 < m) (φ : AdelicBoundedContinuous k m) (hq : IsInvariantRationalUnipotentFromRow m φ) (hz : IsPositiveScalarInvariant φ)
    (h0 : ∫ g, ‖φ g‖ ^ 2 ∂mu0 k m = 0) : φ = 0 := by
  obtain ⟨B, hB⟩ := hsl k m hm
  by_contra hne
  have hF : (⇑φ) ≠ 0 := fun h => hne (BoundedContinuousFunction.ext fun g => by simpa using congrFun h g)
  have hp := (hB 0 ‖φ‖ (⇑φ) φ.continuous.measurable hq (fun g => φ.norm_coe_le_norm g)
    (fun x g => by simp [hz x g])).2.2.2.2 φ.continuous hF
  have e2 : ∫ g, ((‖φ g‖ ^ 2 : ℝ) : ℂ) ∂mu0 k m = ((∫ g, ‖φ g‖ ^ 2 ∂mu0 k m : ℝ) : ℂ) :=
    integral_ofReal
  have e : per 0 (fun g => φ g * conj (φ g)) = ∫ g, ((‖φ g‖ ^ 2 : ℝ) : ℂ) ∂mu0 k m := by
    unfold per mu0
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [e, e2, h0] at hp
  simp at hp

end GeneralLinearForms.Proofs₂.ConvolutionSelfAdjoint
