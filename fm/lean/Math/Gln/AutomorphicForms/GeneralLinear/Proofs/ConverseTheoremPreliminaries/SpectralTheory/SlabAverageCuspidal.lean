import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SpectralTheory.RealScalarMatrix
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Translates.OpenStabilisers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CentralAverage
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

theorem swap_int {X : Type*} [TopologicalSpace X] [mX : MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    (μ : Measure X) [SFinite μ] (P K : Set X) [IsFiniteMeasure (μ.restrict P)] (hK : IsCompact K) (hPK : P ⊆ K) (hP : MeasurableSet P)
    (a b : ℝ) (F : X → ℝ → ℂ) (hF : Continuous (Function.uncurry F)) :
    ∫ x in P, ∫ t in Set.Icc a b, F x t ∂volume ∂μ = ∫ t in Set.Icc a b, ∫ x in P, F x t ∂μ := by
  refine integral_integral_swap ?_
  obtain ⟨C, hC⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hF.continuousOn
  refine Integrable.of_bound hF.aestronglyMeasurable C ?_
  rw [Measure.prod_restrict]
  exact (ae_restrict_iff' (hP.prod measurableSet_Icc)).2 (Eventually.of_forall fun p hp => hC p ⟨hPK hp.1, hp.2⟩)

theorem int_ne (f : ℝ → ℂ) (hf : Continuous f) (t₀ : ℝ) (h0 : f t₀ ≠ 0) :
    ∃ ε > 0, ∫ t in Set.Icc (t₀ - ε) (t₀ + ε), f t ≠ 0 := by
  have hc : 0 < ‖f t₀‖ := norm_pos_iff.2 h0
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuous_iff.1 hf t₀ (‖f t₀‖ / 2) (by linarith)
  refine ⟨δ / 2, by linarith, fun hI => ?_⟩
  have hm : volume (Set.Icc (t₀ - δ / 2) (t₀ + δ / 2)) < ⊤ := measure_Icc_lt_top
  have hb : ∀ t ∈ Set.Icc (t₀ - δ / 2) (t₀ + δ / 2), ‖f t - f t₀‖ ≤ ‖f t₀‖ / 2 := fun t ht => by
    have : dist t t₀ < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
    have h2 := hδf t this
    rw [dist_eq_norm] at h2
    exact h2.le
  have hint : IntegrableOn f (Set.Icc (t₀ - δ / 2) (t₀ + δ / 2)) := hf.integrableOn_Icc
  have e : ∫ t in Set.Icc (t₀ - δ / 2) (t₀ + δ / 2), (f t - f t₀) =
      - (volume.real (Set.Icc (t₀ - δ / 2) (t₀ + δ / 2)) • f t₀) := by
    rw [integral_sub hint (integrable_const _), hI, setIntegral_const, zero_sub]
  have hle := norm_setIntegral_le_of_norm_le_const hm hb
  rw [e, norm_neg, norm_smul] at hle
  have hv : volume.real (Set.Icc (t₀ - δ / 2) (t₀ + δ / 2)) = δ := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  rw [hv, Real.norm_eq_abs, abs_of_pos hδ] at hle
  nlinarith

section
variable {k : Type} [Field k] [NumberField k] {m : ℕ} [AdeleTopologyProperties k]

def D1 (m : ℕ) (a b : ℝ) (D : G k m → ℂ) (g : G k m) : ℂ := ∫ t in Set.Icc a b, E m D g t

theorem D1_cont (hc : St_cont) (hm : MatApi (Ad k) m) (hl : IdeleLogNormProperties k) (ho : OmApi k m) {D : G k m → ℂ} (hD : Continuous D)
    (a b : ℝ) : Continuous (D1 m a b D) :=
  continuous_parametric_integral_of_continuous (E_cont hc hm hl ho hD) isCompact_Icc

theorem centralInvariant_slabAverage (hl : IdeleLogNormProperties k) (ho : OmApi k m) (hm0 : 0 < m) (D : G k m → ℂ) (a b : ℝ) : IsPositiveScalarInvariant (D1 m a b D) := by
  intro x g
  have h := apply_realScalar_mul hl ho hm0 D x g
  unfold z at h
  simp only [D1, h]

theorem centralAverage_invariant (ho : OmApi k m) {D : G k m → ℂ} (hD : IsInvariantRationalUnipotentFromRow m D) (a b : ℝ) : IsInvariantRationalUnipotentFromRow m (D1 m a b D) := by
  intro γ g hγ
  unfold D1
  refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  rw [E_left D _ g t (logNormDet_rat_mul ho γ g), hD γ _ hγ]
  rfl

theorem D1_uni (hl : IdeleLogNormProperties k) (ho : OmApi k m) (D : G k m → ℂ) (a b : ℝ) {i : ℕ} (x : Blk m i → Ad k) (g : G k m) :
    D1 m a b D (uni x * g) = ∫ t in Set.Icc a b, D (uni x * (z k m ((t - lnd g) / m) * g)) := by
  unfold D1
  refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  exact E_left D _ g t (logNormDet_unipotent_mul₂ hl ho x g)

theorem D1_cusp (hb : St_base) {D : G k m → ℂ} (hD : Continuous D) (hcu : IsCuspidalFunction₂ D) (a b : ℝ) (i : ℕ) (hi : 0 < i) (hi' : i < m)
    (g : G k m) : avg (fun x : Blk m i → Ad k => D1 m a b D (uni x * g)) = 0 := by
  have hl := hb.ln k
  have ho := hb.om k m
  have A := hb.avg k (Blk m i)
  obtain ⟨R, hR⟩ := (hb.sa k).2.2.1
  unfold avg
  simp only [D1_uni hl ho]
  have := A.prob
  have := A.haar
  rw [swap_int (mX := MeasurableSpace.pi) (muP k (Blk m i)) _ (Set.univ.pi fun _ => box R) (isCompact_univ_pi fun _ => hb.box k R)
    (Set.pi_mono fun _ _ => hR) (MeasurableSet.univ_pi fun _ => (hb.sa k).2.1) a b
    (fun x t => D (uni x * (z k m ((t - lnd g) / m) * g)))]
  · have h0 : ∀ t : ℝ, ∫ x in Set.univ.pi (fun _ => D0 k), D (uni x * (z k m ((t - lnd g) / m) * g)) ∂muP k (Blk m i) = 0 :=
      fun t => hcu.2 i hi hi' _
    simp only [h0, integral_zero]
  · refine hD.comp (GeneralLinearForms.Proofs₂.PureFormTranslates.cont_uni.comp continuous_fst |>.mul ?_)
    exact ((z_cont hb.cont (hb.mat (Ad k) m) hl).comp ((continuous_snd.sub continuous_const).div_const _)).mul continuous_const

theorem cuspidal_slabAverage (hb : St_base) {D : G k m → ℂ} (hD : Continuous D) (hcu : IsCuspidalFunction₂ D) (a b : ℝ) : IsCuspidalFunction₂ (D1 m a b D) :=
  ⟨centralAverage_invariant (hb.om k m) hcu.1 a b, fun i hi hi' g => D1_cusp hb hD hcu a b i hi hi' g⟩

end
end GeneralLinearForms.Proofs₂.CentralAverage
