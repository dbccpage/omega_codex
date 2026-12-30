import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.SeriesOnBand
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BandIntegrals.Invariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InvariantPairingConstruction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.BandIdentityComparison (logDet_mul_eq_add₂ logDet_continuous logDet_rational measurableSet_logDet_mem_Icc)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem det_scalarMatrix_eq_pow₂ {R : Type} [CommRing R] (z : Rˣ) : GeneralLinearGroup.det (blockScalarDiagonal n z : GL (Fin n) R) = z ^ n := by
  apply Units.ext
  rw [GeneralLinearGroup.val_det_apply]
  show (Matrix.diagonal (fun a : Fin n => if a.val < n then z.val else 1)).det = _
  rw [Matrix.det_diagonal]
  simp

theorem ideleLogNorm_pow_eq_mul (hl : IdeleLogNormProperties k) (z : (Ad k)ˣ) (m : ℕ) : ln (z ^ m) = m * ln z := by
  induction m with
  | zero =>
    have := hl.mul 1 1
    rw [mul_one] at this
    simp; linarith
  | succ m ih => rw [pow_succ, hl.mul, ih]; push_cast; ring

theorem logNormDet_scalarMatrix₃ (l : AllIdeleLogNormProperties) (z : (Ad k)ˣ) : lnd (blockScalarDiagonal n z : G k n) = n * ln z := by
  unfold lnd; rw [det_scalarMatrix_eq_pow₂, ideleLogNorm_pow_eq_mul (l k)]

theorem logNormDet_scalar_realIdele (l : AllIdeleLogNormProperties) (hn : 0 < n) (x : ℝ) : lnd (blockScalarDiagonal n (RankinSelbergDefinitions.zr k (x / n)) : G k n) = x := by
  rw [logNormDet_scalarMatrix₃ l, ((l k).zr _).1]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem slice_meas (l : AllIdeleLogNormProperties) (c : ℝ) : MeasurableSet {g : G k n | lnd g = c} :=
  (logDet_continuous l).measurable (measurableSet_singleton c)

variable [AdeleTopologyProperties k]

theorem slice_const (l : AllIdeleLogNormProperties) (hR : St_right) (hn : 0 < n) (c c' : ℝ) : qm k n n {g : G k n | lnd g = c} = qm k n n {g : G k n | lnd g = c'} := by
  have h := (hR k n n ({g : G k n | lnd g = c}.indicator 1) (measurable_one.indicator (slice_meas l c)) (fun γ g _ => by
    simp only [Set.indicator, Set.mem_ofPred_eq, logDet_mul_eq_add₂ l, logDet_rational l, zero_add, Pi.one_apply])).1 (blockScalarDiagonal n (RankinSelbergDefinitions.zr k ((c - c') / n)))
  rw [lintegral_indicator_one (slice_meas l c)] at h
  rw [← h, ← lintegral_indicator_one (slice_meas l c')]
  refine lintegral_congr fun g => ?_
  simp only [Set.indicator, Set.mem_ofPred_eq, logDet_mul_eq_add₂ l, logNormDet_scalar_realIdele l hn, Pi.one_apply]
  congr 1
  exact propext ⟨fun h => by linarith, fun h => by linarith⟩

theorem slice_null (l : AllIdeleLogNormProperties) (hR : St_right) (hb : BandVolumeFinite) (hn : 0 < n) (c : ℝ) : qm k n n {g : G k n | lnd g = c} = 0 := by
  by_contra h0
  have hd : Pairwise (Function.onFun Disjoint fun i : ℕ => {g : G k n | lnd g = 1 / ((i : ℝ) + 1)}) := by
    intro i j hij
    refine Set.disjoint_left.2 fun g (h1 : lnd g = _) (h2 : lnd g = _) => hij ?_
    rw [h1] at h2
    have p1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have p2 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    field_simp at h2
    exact_mod_cast (by linarith : (i : ℝ) = j)
  have h1 := measure_iUnion hd (fun i => slice_meas l _) (μ := qm k n n)
  rw [tsum_congr fun i : ℕ => slice_const l hR hn (1 / ((i : ℝ) + 1)) c] at h1
  rw [ENNReal.tsum_const_eq_top_of_ne_zero h0] at h1
  have h2 : qm k n n (⋃ i : ℕ, {g : G k n | lnd g = 1 / ((i : ℝ) + 1)}) ≤ qm k n n {g | lnd g ∈ Set.Icc (0 : ℝ) 1} := by
    refine measure_mono (Set.iUnion_subset fun i g (hg : lnd g = _) => ?_)
    show lnd g ∈ Set.Icc (0 : ℝ) 1
    rw [hg]
    have p1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    exact ⟨by positivity, by rw [div_le_one p1]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]⟩
  rw [h1] at h2
  exact absurd ((hb k n hn).1 0 1) (not_lt.2 h2)

theorem period_zero_eq_integral_band (l : AllIdeleLogNormProperties) (hR : St_right) (hb : BandVolumeFinite) (hn : 0 < n) (F : G k n → ℂ) : per 0 F = ∫ g, F g ∂mb k n 1 := by
  unfold per mb
  have e : ({g : G k n | lnd g ∈ Set.Icc (0 : ℝ) 1} : Set (G k n)) =ᵐ[qm k n n] {g : G k n | lnd g ∈ Set.Ico (0 : ℝ) 1} := by
    have := (measure_eq_zero_iff_ae_notMem).1 (slice_null (k := k) (n := n) l hR hb hn 1)
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [this] with g hg
    exact ⟨fun h => ⟨h.1, lt_of_le_of_ne h.2 hg⟩, fun h => ⟨h.1, h.2.le⟩⟩
  rw [Measure.restrict_congr_set e]
  simp

theorem isFiniteMeasure_mb_one (hb : BandVolumeFinite) (hn : 0 < n) : IsFiniteMeasure (mb k n 1) := by
  refine ⟨?_⟩
  unfold mb
  rw [Measure.restrict_apply_univ]
  exact (measure_mono fun g (h : lnd g ∈ Set.Ico (0 : ℝ) 1) => (⟨h.1, h.2.le⟩ : lnd g ∈ Set.Icc (0 : ℝ) 1)).trans_lt ((hb k n hn).1 0 1)

structure IsMeasurableCentralInvariant₂ (F : G k n → ℂ) : Prop where
  m : Measurable F
  q : IsInvariantRationalUnipotentFromRow n F
  z : ∀ z g, F (blockScalarDiagonal n z * g) = F g

theorem per_tr (l : AllIdeleLogNormProperties) (hR : St_right) (hb : BandVolumeFinite) (hn : 0 < n) {F : G k n → ℂ} (h : IsMeasurableCentralInvariant₂ F) (y : G k n) : per 0 (fun g => F (g * y)) = per 0 F := by
  rw [period_zero_eq_integral_band l hR hb hn, period_zero_eq_integral_band l hR hb hn]
  exact ((hb k n hn).2 (RankinSelbergDefinitions.zr k (-1 / n)) 1 F one_pos (logNormDet_scalar_realIdele l hn (-1)) h.m h.q (h.z _)).1 y

theorem intg (hb : BandVolumeFinite) (hn : 0 < n) {F : G k n → ℂ} (m : Measurable F) {C : ℝ} (hC : ∀ g, ‖F g‖ ≤ C) : Integrable F (mb k n 1) := by
  have := isFiniteMeasure_mb_one (k := k) hb hn
  exact Integrable.of_bound m.aestronglyMeasurable C (Eventually.of_forall hC)

end GeneralLinearForms.Proofs₂.InvariantPairingConstruction
