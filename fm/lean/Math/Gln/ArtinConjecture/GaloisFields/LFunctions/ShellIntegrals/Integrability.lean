import Gln.ArtinConjecture.GaloisFields.LFunctions.ShellIntegrals.Finiteness
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding Filter Topology
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.ShellIntegralContinuity
variable {x : LF}

variable {k : ℕ}

instance om1 : OpensMeasurableSpace (x.K × (Fin (k + 1) → x.K)) := inferInstance
instance om2 : OpensMeasurableSpace ((RamanujanSelberg.KO x.v (k + 2) × x.K) × (Fin (k + 1) → x.K)) := inferInstance
instance sc1 : SecondCountableTopologyEither (x.K × (Fin (k + 1) → x.K)) ℂ := inferInstance
instance sc2 : SecondCountableTopologyEither ((RamanujanSelberg.KO x.v (k + 2) × x.K) × (Fin (k + 1) → x.K)) ℂ := inferInstance

theorem continuousOn_shellIntegrand {D : Ms x} {W : x.G (k + 2) → ℂ} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x (k + 2)} (s : ℂ)
    (a : Fin (k + 2) → ℤ) (hE : IsElementaryFunction D f m Φ) (hK : ∀ g j : x.G (k + 2), InPrincipalCongruenceSubgroup m j.val → W (g * j) = W g) :
    ContinuousOn (fun q : RamanujanSelberg.KO x.v (k + 2) × (x.K × (Fin (k + 1) → x.K)) => ShellIntegrandInCoordinates₂ D W Φ s a q.1 q.2.1 q.2.2)
      {q | q.2.1 ≠ 0} := by
  have hG : Continuous fun q : RamanujanSelberg.KO x.v (k + 2) × (x.K × (Fin (k + 1) → x.K)) => UniformizerPowerGL D a * q.1.1 :=
    continuous_const.mul (continuous_subtype_val.comp continuous_fst)
  have h1 : Continuous fun q : RamanujanSelberg.KO x.v (k + 2) × (x.K × (Fin (k + 1) → x.K)) => W (UniformizerPowerGL D a * q.1.1) :=
    (W_cont W hK).comp hG
  have h2 : Continuous fun q : RamanujanSelberg.KO x.v (k + 2) × (x.K × (Fin (k + 1) → x.K)) => (D.ψ (q.2.2 (Fin.last k)) : ℂ) :=
    continuous_subtype_val.comp (D.cont.comp ((continuous_apply _).comp (continuous_snd.comp continuous_snd)))
  have hM : Continuous fun q : RamanujanSelberg.KO x.v (k + 2) × (x.K × (Fin (k + 1) → x.K)) =>
      cm (Fin.cons q.2.1 q.2.2 : Fin (k + 2) → x.K) * (UniformizerPowerGL D a * q.1.1).val :=
    ((ArtinGaloisProofs.z6int2.cm_cont _).comp (Continuous.finCons (continuous_fst.comp continuous_snd)
      (continuous_snd.comp continuous_snd))).matrix_mul (Units.continuous_val.comp hG)
  have h3 : ContinuousOn (fun q : RamanujanSelberg.KO x.v (k + 2) × (x.K × (Fin (k + 1) → x.K)) =>
      Φ (cm (Fin.cons q.2.1 q.2.2 : Fin (k + 2) → x.K) * (UniformizerPowerGL D a * q.1.1).val)) {q | q.2.1 ≠ 0} := by
    refine (phi_contOn hE).comp hM.continuousOn fun q hq => ?_
    show (cm (Fin.cons q.2.1 q.2.2 : Fin (k + 2) → x.K) * (UniformizerPowerGL D a * q.1.1).val).det ≠ 0
    rw [det_mul]
    have hc0 : (Fin.cons q.2.1 q.2.2 : Fin (k + 2) → x.K) 0 ≠ 0 := by simpa using hq
    exact mul_ne_zero (norm_ne_zero_iff.1 (by rw [ArtinGaloisProofs.z6int2.cm_det]; exact norm_ne_zero_iff.2 hc0))
      (ArtinGaloisProofs.z6int2.det_ne _)
  exact (h1.continuousOn.mul (continuousOn_const.mul h2.continuousOn)).mul h3

attribute [local irreducible] ShellIntegrandInCoordinates₂

theorem integ_of {Z : Type} [MeasurableSpace Z] {μ : Measure Z} (F : Z → ℂ) (S : Set Z) (K₀ : ℝ)
    (hS : MeasurableSet S) (hSf : μ S ≠ ∞) (hF : AEStronglyMeasurable F μ)
    (hb : ∀ᵐ q ∂μ, ‖F q‖ ≤ S.indicator (fun _ => K₀) q) : Integrable F μ :=
  Integrable.mono' ((integrable_indicator_iff hS).2 (integrableOn_const hSf)) hF hb


set_option maxHeartbeats 800000 in
theorem integ_slice {D : Ms x} {W : x.G (k + 2) → ℂ} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x (k + 2)} (s : ℂ)
    (a : Fin (k + 2) → ℤ) (hE : IsElementaryFunction D f m Φ) (hK : ∀ g j : x.G (k + 2), InPrincipalCongruenceSubgroup m j.val → W (g * j) = W g)
    (kk : RamanujanSelberg.KO x.v (k + 2)) :
    Integrable (fun p : x.K × (Fin (k + 1) → x.K) => ShellIntegrandInCoordinates₂ D W Φ s a kk p.1 p.2)
      (D.dx.prod (Measure.pi fun _ : Fin (k + 1) => D.dx)) := by
  have := D.haar
  obtain ⟨K₀, R, hK₀, hb⟩ := exists_integrand_bound_and_support s a hE hK
  set box : Set (Fin (k + 1) → x.K) := Set.univ.pi fun _ => Metric.closedBall (0 : x.K) R with hbox
  have hboxm : MeasurableSet box := MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet
  have hboxf : (Measure.pi fun _ : Fin (k + 1) => D.dx) box ≠ ∞ := by
    rw [hbox, Measure.pi_pi]
    exact (ENNReal.prod_lt_top fun i _ => (isCompact_closedBall (0 : x.K) R).measure_lt_top).ne
  have hae : ∀ᵐ p ∂(D.dx.prod (Measure.pi fun _ : Fin (k + 1) => D.dx)), p ∈ {p : x.K × (Fin (k + 1) → x.K) | p.1 ≠ 0} :=
    Measure.quasiMeasurePreserving_fst.ae (ae_ne_zero D)
  have hg : Continuous (fun p : x.K × (Fin (k + 1) → x.K) => ((kk, p) : RamanujanSelberg.KO x.v (k + 2) × (x.K × (Fin (k + 1) → x.K)))) :=
    continuous_const.prodMk continuous_id
  have hc : ContinuousOn (fun p : x.K × (Fin (k + 1) → x.K) => ShellIntegrandInCoordinates₂ D W Φ s a kk p.1 p.2) {p | p.1 ≠ 0} :=
    ContinuousOn.comp (continuousOn_shellIntegrand s a hE hK) hg.continuousOn (fun p hp => hp)
  have hU : MeasurableSet {p : x.K × (Fin (k + 1) → x.K) | p.1 ≠ 0} :=
    (isOpen_ne_fun continuous_fst continuous_const).measurableSet
  have hF := hc.aestronglyMeasurable (μ := D.dx.prod (Measure.pi fun _ : Fin (k + 1) => D.dx)) hU
  rw [Measure.restrict_eq_self_of_ae_mem hae] at hF
  refine integ_of _ (Metric.closedBall (0 : x.K) R ×ˢ box) K₀ (Metric.isClosed_closedBall.measurableSet.prod hboxm)
    (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top (isCompact_closedBall (0 : x.K) R).measure_lt_top.ne hboxf) hF ?_
  filter_upwards [hae] with p hp
  by_cases h0 : ShellIntegrandInCoordinates₂ D W Φ s a kk p.1 p.2 = 0
  · rw [h0, norm_zero]; exact Set.indicator_nonneg (fun _ _ => hK₀) _
  · obtain ⟨h1, h2⟩ := (hb kk p.1 p.2 hp).2 h0
    have hm : p ∈ Metric.closedBall (0 : x.K) R ×ˢ box :=
      ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact h1,
       fun i _ => by rw [Metric.mem_closedBall, dist_zero_right]; exact h2 i⟩
    rw [Set.indicator_of_mem hm]; exact (hb kk p.1 p.2 hp).1

set_option maxHeartbeats 800000 in
theorem integ_all {D : Ms x} {W : x.G (k + 2) → ℂ} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x (k + 2)} (s : ℂ)
    (a : Fin (k + 2) → ℤ) (hE : IsElementaryFunction D f m Φ) (hK : ∀ g j : x.G (k + 2), InPrincipalCongruenceSubgroup m j.val → W (g * j) = W g) :
    Integrable (fun q : (RamanujanSelberg.KO x.v (k + 2) × x.K) × (Fin (k + 1) → x.K) => ShellIntegrandInCoordinates₂ D W Φ s a q.1.1 q.1.2 q.2)
      (((D.dk (k + 2)).prod D.dx).prod (Measure.pi fun _ : Fin (k + 1) => D.dx)) := by
  have := D.haar
  have := D.haarK (k + 2)
  obtain ⟨K₀, R, hK₀, hb⟩ := exists_integrand_bound_and_support s a hE hK
  set box : Set (Fin (k + 1) → x.K) := Set.univ.pi fun _ => Metric.closedBall (0 : x.K) R with hbox
  have hboxm : MeasurableSet box := MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet
  have hboxf : (Measure.pi fun _ : Fin (k + 1) => D.dx) box ≠ ∞ := by
    rw [hbox, Measure.pi_pi]
    exact (ENNReal.prod_lt_top fun i _ => (isCompact_closedBall (0 : x.K) R).measure_lt_top).ne
  have hkf : D.dk (k + 2) Set.univ ≠ ∞ := isCompact_univ.measure_lt_top.ne
  have hae : ∀ᵐ q ∂(((D.dk (k + 2)).prod D.dx).prod (Measure.pi fun _ : Fin (k + 1) => D.dx)),
      q ∈ {q : (RamanujanSelberg.KO x.v (k + 2) × x.K) × (Fin (k + 1) → x.K) | q.1.2 ≠ 0} :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae (ae_ne_zero D))
  have hg : Continuous (fun q : (RamanujanSelberg.KO x.v (k + 2) × x.K) × (Fin (k + 1) → x.K) =>
      ((q.1.1, (q.1.2, q.2)) : RamanujanSelberg.KO x.v (k + 2) × (x.K × (Fin (k + 1) → x.K)))) :=
    (continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hc : ContinuousOn (fun q : (RamanujanSelberg.KO x.v (k + 2) × x.K) × (Fin (k + 1) → x.K) => ShellIntegrandInCoordinates₂ D W Φ s a q.1.1 q.1.2 q.2)
      {q | q.1.2 ≠ 0} :=
    ContinuousOn.comp (continuousOn_shellIntegrand s a hE hK) hg.continuousOn (fun q hq => hq)
  have hU : MeasurableSet {q : (RamanujanSelberg.KO x.v (k + 2) × x.K) × (Fin (k + 1) → x.K) | q.1.2 ≠ 0} :=
    (isOpen_ne_fun (continuous_snd.comp continuous_fst) continuous_const).measurableSet
  have hF := hc.aestronglyMeasurable
    (μ := ((D.dk (k + 2)).prod D.dx).prod (Measure.pi fun _ : Fin (k + 1) => D.dx)) hU
  rw [Measure.restrict_eq_self_of_ae_mem hae] at hF
  refine integ_of _ ((Set.univ ×ˢ Metric.closedBall (0 : x.K) R) ×ˢ box) K₀
    ((MeasurableSet.univ.prod Metric.isClosed_closedBall.measurableSet).prod hboxm)
    (by
      rw [Measure.prod_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hkf (isCompact_closedBall (0 : x.K) R).measure_lt_top.ne) hboxf)
    hF ?_
  filter_upwards [hae] with q hq
  by_cases h0 : ShellIntegrandInCoordinates₂ D W Φ s a q.1.1 q.1.2 q.2 = 0
  · rw [h0, norm_zero]; exact Set.indicator_nonneg (fun _ _ => hK₀) _
  · obtain ⟨h1, h2⟩ := (hb q.1.1 q.1.2 q.2 hq).2 h0
    have hm : q ∈ (Set.univ ×ˢ Metric.closedBall (0 : x.K) R) ×ˢ box :=
      ⟨⟨trivial, by rw [Metric.mem_closedBall, dist_zero_right]; exact h1⟩,
       fun i _ => by rw [Metric.mem_closedBall, dist_zero_right]; exact h2 i⟩
    rw [Set.indicator_of_mem hm]; exact (hb q.1.1 q.1.2 q.2 hq).1

end ArtinGaloisProofs.ShellIntegralContinuity
