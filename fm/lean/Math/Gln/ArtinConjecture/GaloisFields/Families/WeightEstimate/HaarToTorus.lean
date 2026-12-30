import Gln.ArtinConjecture.GaloisFields.Families.WeightEstimate.TracePolynomials
import Gln.ArtinConjecture.GaloisFields.Families.WeightEstimate.PolynomialMajorant
set_option autoImplicit false
open MeasureTheory Real Matrix ArtinGalois.AW
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.TraceWeightEstimate

set_option maxHeartbeats 800000 in
theorem haar_le_torus {n : ℕ} {sp : Prop} {k : ℕ} (μ : Measure (grp n sp)) [IsProbabilityMeasure μ] (m : ℕ)
    (κ : ℂ) (hκ : ‖κ‖ ≤ 1) (r δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (c : ℝ) (hc : 0 < c)
    (tS : (Fin k → ℂ) → Fin (2 * n + 1) → ℂ) (alt : (Fin k → ℂ) → ℂ) (A : ℝ) (hA0 : 0 ≤ A)
    (hA : ∀ θ, ‖alt (tpt θ)‖ ≤ A) (f : (Fin k → ℝ) → ℝ) (hfc : Continuous f)
    (hf : ∀ θ, (κ * ((ArtinGalois.PW.mkG n sp (Matrix.diagonal (tS (tpt θ)))).val.val ^ m).trace).re = f θ)
    (hW : ∀ F ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp, ∫ g, F g ∂μ = (c : ℂ)⁻¹ *
      ArtinGalois.AutomorphicAnalyticInputs.torusMean (fun x => F (ArtinGalois.PW.mkG n sp (Matrix.diagonal (tS x))) * ((‖alt x‖ ^ 2 : ℝ) : ℂ))) :
    μ {g | |(κ * (g.val.val ^ m).trace).re - r| ≤ δ} ≤
      ENNReal.ofReal (A ^ 2 / c * ((volume ({θ | |f θ - r| ≤ 2 * δ} ∩ unitBox₂ k)).toReal + ε)) := by
  set tt : grp n sp → ℂ := fun g => (g.val.val ^ m).trace with htt
  set D : ℝ := ((2 * n + 1 : ℝ) + |r|) ^ 2 with hD
  obtain ⟨q, hq⟩ := majorant δ ε D hδ hε
  have hbnd : ∀ z : ℂ, ‖z‖ ≤ 2 * n + 1 → ((κ * z).re - r) ^ 2 ∈ Set.Icc (0 : ℝ) D := fun z hz => by
    refine ⟨sq_nonneg _, ?_⟩
    have h1 : |(κ * z).re| ≤ 2 * n + 1 := (Complex.abs_re_le_norm _).trans (by
      rw [norm_mul]; calc ‖κ‖ * ‖z‖ ≤ 1 * (2 * n + 1) := mul_le_mul hκ hz (norm_nonneg _) zero_le_one
        _ = _ := one_mul _)
    have h2 : |(κ * z).re - r| ≤ 2 * n + 1 + |r| := (abs_sub _ _).trans (by linarith)
    rw [hD, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have hφ : ∀ g, ((κ * tt g).re - r) ^ 2 ∈ Set.Icc (0 : ℝ) D := fun g => hbnd _ (tr_pow_bound n sp m g)
  have hφθ : ∀ θ, (f θ - r) ^ 2 ∈ Set.Icc (0 : ℝ) D := fun θ => by
    rw [← hf θ]; exact hbnd _ (tr_pow_bound n sp m _)
  set Q : grp n sp → ℝ := fun g => q.eval (((κ * tt g).re - r) ^ 2) with hQ
  have hQc : Continuous Q := (Polynomial.continuous q).comp
    (((Complex.continuous_re.comp (continuous_const.mul (tr_pow_cont n sp m))).sub continuous_const).pow 2)
  have hQb : ∀ g, 0 ≤ Q g ∧ Q g ≤ 1 + ε := fun g => by
    obtain ⟨-, h0, h1⟩ := hq _ (hφ g)
    exact ⟨h0, h1.trans (by split_ifs <;> linarith)⟩
  have hQint : Integrable Q μ :=
    Integrable.of_bound hQc.aestronglyMeasurable (1 + ε) (ae_of_all _ fun g => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hQb g).1]; exact (hQb g).2)
  set S := {g : grp n sp | |(κ * tt g).re - r| ≤ δ} with hS
  have hSm : MeasurableSet S :=
    measurableSet_le (((Complex.continuous_re.comp (continuous_const.mul (tr_pow_cont n sp m))).sub
      continuous_const).abs.measurable) measurable_const
  have h1 : μ.real S ≤ ∫ g, Q g ∂μ := by
    rw [← integral_indicator_one hSm]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hSm) hQint fun g => ?_
    by_cases hg : g ∈ S
    · rw [Set.indicator_of_mem hg]
      have : ((κ * tt g).re - r) ^ 2 ≤ δ ^ 2 := by
        have := (abs_le.1 (show |(κ * tt g).re - r| ≤ δ from hg)); nlinarith
      exact (hq _ (hφ g)).1 this
    · rw [Set.indicator_of_notMem hg]; exact (hQb g).1
  set F : grp n sp → ℂ := fun g => ((Q g : ℝ) : ℂ) with hF
  have hFmem : F ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp := polynomial_eval_re_trace_pow_mem_tracePolynomials n sp m κ r q
  have h2 : ∫ g, Q g ∂μ = (∫ g, F g ∂μ).re := by rw [hF, integral_complex_ofReal, Complex.ofReal_re]
  rw [hW F hFmem] at h2
  set Gt : (Fin k → ℝ) → ℝ := fun θ => q.eval ((f θ - r) ^ 2) * ‖alt (tpt θ)‖ ^ 2 with hGt
  have htm : ArtinGalois.AutomorphicAnalyticInputs.torusMean (fun x => F (ArtinGalois.PW.mkG n sp (Matrix.diagonal (tS x))) * ((‖alt x‖ ^ 2 : ℝ) : ℂ)) =
      ((∫ θ in unitBox₂ k, Gt θ : ℝ) : ℂ) := by
    rw [torusMean_eq, ← integral_complex_ofReal]
    congr 1
    funext θ
    simp only [hF, hQ, hGt]
    rw [show (κ * tt (ArtinGalois.PW.mkG n sp (Matrix.diagonal (tS (tpt θ))))).re = f θ from hf θ]
    push_cast; ring
  rw [htm] at h2
  have hre : ((c : ℂ)⁻¹ * ((∫ θ in unitBox₂ k, Gt θ : ℝ) : ℂ)).re = c⁻¹ * ∫ θ in unitBox₂ k, Gt θ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre] at h2
  set T := {θ : Fin k → ℝ | |f θ - r| ≤ 2 * δ} with hTd
  have hTm : MeasurableSet T := measurableSet_le ((hfc.sub continuous_const).abs.measurable) measurable_const
  have h4 : ∫ θ in unitBox₂ k, Gt θ ≤ ∫ θ in unitBox₂ k, A ^ 2 * (T.indicator (fun _ => (1 : ℝ)) θ + ε) := by
    haveI : IsFiniteMeasure (volume.restrict (unitBox₂ k)) := ⟨by rw [Measure.restrict_apply_univ, volume_unitBox₂]; exact ENNReal.one_lt_top⟩
    refine integral_mono_of_nonneg (ae_of_all _ fun θ => ?_) (((integrable_const (1 : ℝ)).indicator hTm).add
      (integrable_const ε) |>.const_mul _) (ae_of_all _ fun θ => ?_)
    · exact mul_nonneg (hq _ (hφθ θ)).2.1 (sq_nonneg _)
    · obtain ⟨-, h0, hle⟩ := hq _ (hφθ θ)
      have hind : (if (f θ - r) ^ 2 ≤ 4 * δ ^ 2 then (1 : ℝ) else 0) ≤ T.indicator (fun _ => (1 : ℝ)) θ := by
        split_ifs with ht
        · have : |f θ - r| ≤ 2 * δ := by
            have h' : (f θ - r) ^ 2 ≤ (2 * δ) ^ 2 := by nlinarith
            exact abs_le_of_sq_le_sq' h' (by linarith) |> fun h => abs_le.2 h
          rw [Set.indicator_of_mem (show θ ∈ T from this)]
        · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
      have hA2 : ‖alt (tpt θ)‖ ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hA θ) 2
      calc q.eval ((f θ - r) ^ 2) * ‖alt (tpt θ)‖ ^ 2 ≤ (T.indicator (fun _ => (1 : ℝ)) θ + ε) * A ^ 2 :=
            mul_le_mul (by linarith) hA2 (sq_nonneg _) (by
              have := Set.indicator_nonneg (fun _ _ => zero_le_one) θ (s := T) (f := fun _ => (1 : ℝ)); linarith)
        _ = A ^ 2 * (T.indicator (fun _ => (1 : ℝ)) θ + ε) := by ring
  have h5 : ∫ θ in unitBox₂ k, A ^ 2 * (T.indicator (fun _ => (1 : ℝ)) θ + ε) = A ^ 2 * ((volume (T ∩ unitBox₂ k)).toReal + ε) := by
    haveI : IsFiniteMeasure (volume.restrict (unitBox₂ k)) := ⟨by rw [Measure.restrict_apply_univ, volume_unitBox₂]; exact ENNReal.one_lt_top⟩
    rw [integral_const_mul, integral_add ((integrable_const (1 : ℝ)).indicator hTm) (integrable_const ε),
      integral_indicator_const _ hTm, integral_const]
    simp [Measure.real, Measure.restrict_apply hTm, volume_unitBox₂]
  have hfin : μ S = ENNReal.ofReal (μ.real S) := (ENNReal.ofReal_toReal (measure_ne_top μ S)).symm
  rw [hfin]
  refine ENNReal.ofReal_le_ofReal ?_
  calc μ.real S ≤ c⁻¹ * ∫ θ in unitBox₂ k, Gt θ := h1.trans (le_of_eq h2)
    _ ≤ c⁻¹ * (A ^ 2 * ((volume (T ∩ unitBox₂ k)).toReal + ε)) :=
        mul_le_mul_of_nonneg_left (h4.trans (le_of_eq h5)) (inv_nonneg.2 hc.le)
    _ = A ^ 2 / c * ((volume (T ∩ unitBox₂ k)).toReal + ε) := by ring


theorem norm_snocInvProd_torusPoint {n : ℕ} (θ : Fin (2 * n) → ℝ) (a : Fin (2 * n + 1)) : ‖ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (tpt θ) a‖ = 1 := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd
  refine Fin.lastCases ?_ (fun j => ?_) a
  · rw [Fin.snoc_last, norm_inv, norm_prod]; simp [norm_torusPoint_apply]
  · rw [Fin.snoc_castSucc]; exact norm_torusPoint_apply θ j

theorem norm_altA_zero_le_factorial {n : ℕ} (θ : Fin (2 * n) → ℝ) :
    ‖ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL 0 (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (tpt θ))‖ ≤ ((2 * n + 1).factorial : ℝ) := by
  unfold ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL
  have := det_norm_le (Matrix.of fun i j : Fin (2 * n + 1) => ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (tpt θ) j ^ ((0 : Fin (2 * n + 1) → ℤ) i + (2 * n + 1 : ℕ) - 1 - i.val))
    1 zero_le_one (fun i j => by rw [Matrix.of_apply, norm_zpow, norm_snocInvProd_torusPoint, _root_.one_zpow])
  simpa using this

theorem norm_altC_zero_le_factorial_mul_two_pow {n : ℕ} (θ : Fin n → ℝ) :
    ‖ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorSp 0 (tpt θ)‖ ≤ (n.factorial : ℝ) * 2 ^ n := by
  unfold ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorSp
  have := det_norm_le (Matrix.of fun i j : Fin n => tpt θ j ^ ((0 : Fin n → ℤ) i + n - i.val) - tpt θ j ^ (-((0 : Fin n → ℤ) i + n - i.val)))
    2 (by norm_num) (fun i j => by
      rw [Matrix.of_apply]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_zpow, norm_zpow, norm_torusPoint_apply, _root_.one_zpow, _root_.one_zpow]; norm_num)
  simpa using this

theorem trace_pow_diagonal_snocInvProd (n : ℕ) (sp : Prop) (hsp : sp) (m : ℕ) (θ : Fin (2 * n) → ℝ) :
    ((ArtinGalois.PW.mkG n sp (Matrix.diagonal (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (tpt θ)))).val.val ^ m).trace = ∑ a, (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (tpt θ) a) ^ m := by
  obtain ⟨hU, hG⟩ := diagonal_snocInvProd_mem_grp n sp hsp (tpt θ) (norm_torusPoint_apply θ)
  have h : ∃ hU : Matrix.diagonal (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (tpt θ)) ∈ ArtinGalois.AW.OddUnitaryGroup n,
      (⟨Matrix.diagonal (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (tpt θ)), hU⟩ : ArtinGalois.AW.OddUnitaryGroup n) ∈ grp n sp := ⟨hU, hG⟩
  rw [ArtinGalois.PW.mkG, dif_pos h]
  simp only
  rw [Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

theorem trace_pow_diagonal_symplecticTorus (n : ℕ) (sp : Prop) (hsp : ¬ sp) (m : ℕ) (θ : Fin n → ℝ) :
    ((ArtinGalois.PW.mkG n sp (Matrix.diagonal (ArtinGalois.BaseChangeLemmaOfInputs.tSp (tpt θ)))).val.val ^ m).trace = ∑ a, (ArtinGalois.BaseChangeLemmaOfInputs.tSp (tpt θ) a) ^ m := by
  obtain ⟨hU, hG⟩ := diag_tSp_mem n sp hsp (tpt θ) (norm_torusPoint_apply θ)
  have h : ∃ hU : Matrix.diagonal (ArtinGalois.BaseChangeLemmaOfInputs.tSp (tpt θ)) ∈ ArtinGalois.AW.OddUnitaryGroup n,
      (⟨Matrix.diagonal (ArtinGalois.BaseChangeLemmaOfInputs.tSp (tpt θ)), hU⟩ : ArtinGalois.AW.OddUnitaryGroup n) ∈ grp n sp := ⟨hU, hG⟩
  rw [ArtinGalois.PW.mkG, dif_pos h]
  simp only
  rw [Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

end ArtinGaloisProofs.TraceWeightEstimate
