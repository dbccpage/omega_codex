import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GaussSums.DeterminantExpansion
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.LocalTestFunctions.LocalConstancy

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaFiniteSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral (ball_kl norm_matrix_le_iff_entries)
open GeneralLinearForms.Proofs₂.SupportCuttingStep (add_bd sub_bd)
open GeneralLinearForms.Proofs₂.DeepTwistGaussSums (unit_near det_near nrm_one)

theorem decomp {E : Type} [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] (ν : Measure E) [IsFiniteMeasureOnCompacts ν]
    (Λ : AddSubgroup E) (δ R : ℝ) (hδ : 0 < δ) (hΛ : ∀ w, w ∈ Λ ↔ ‖w‖ ≤ δ) :
    ∃ (Q : Finset (E ⧸ Λ)) (c : E ⧸ Λ → ℂ), ∀ G : E → ℂ, (∀ x w, w ∈ Λ → G (x + w) = G x) → (∀ x, G x ≠ 0 → ‖x‖ ≤ R) →
      ∫ x, G x ∂ν = ∑ q ∈ Q, c q * G q.out := by
  obtain ⟨t, -, ht⟩ := (isCompact_closedBall (0 : E) R).elim_nhds_subcover (fun x => Metric.closedBall x δ) (fun x _ => Metric.closedBall_mem_nhds x hδ)
  refine ⟨t.image (QuotientAddGroup.mk), fun q => ∫ x, (Metric.closedBall q.out δ).indicator (fun _ => (1 : ℂ)) x ∂ν, fun G h1 h2 => ?_⟩
  have mem : ∀ (x y : E), x ∈ Metric.closedBall y δ ↔ (QuotientAddGroup.mk x : E ⧸ Λ) = QuotientAddGroup.mk y := fun x y => by
    rw [QuotientAddGroup.eq, hΛ, Metric.mem_closedBall, dist_eq_norm, neg_add_eq_sub, norm_sub_rev]
  have mem' : ∀ (x : E) (q : E ⧸ Λ), x ∈ Metric.closedBall q.out δ ↔ (QuotientAddGroup.mk x : E ⧸ Λ) = q := fun x q => by
    rw [mem, QuotientAddGroup.out_eq']
  have pt : ∀ x, G x = ∑ q ∈ t.image (QuotientAddGroup.mk : E → E ⧸ Λ), G q.out * (Metric.closedBall q.out δ).indicator (fun _ => (1 : ℂ)) x := fun x => by
    have : ∀ q : E ⧸ Λ, G q.out * (Metric.closedBall q.out δ).indicator (fun _ => (1 : ℂ)) x = if (QuotientAddGroup.mk x : E ⧸ Λ) = q then G q.out else 0 := fun q => by
      rw [Set.indicator_apply]
      simp only [mem', mul_ite, mul_one, mul_zero]
    simp only [this, Finset.sum_ite_eq]
    split_ifs with hx
    · have hw : -x + (QuotientAddGroup.mk x : E ⧸ Λ).out ∈ Λ := by rw [← QuotientAddGroup.eq, QuotientAddGroup.out_eq']
      have := h1 x _ hw
      rw [add_neg_cancel_left] at this
      exact this.symm
    · by_contra h0
      have hx0 : x ∈ Metric.closedBall (0 : E) R := by rw [mem_closedBall_zero_iff]; exact h2 x h0
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht hx0)
      exact hx (Finset.mem_image.2 ⟨y, hy, ((mem x y).1 hxy).symm⟩)
  conv_lhs => enter [2, x]; rw [pt x]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_const_mul, mul_comm]
  · intro q _
    refine Integrable.const_mul ?_ _
    exact (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2 (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)

variable {F : Type} [NormedField F] [IsUltrametricDist F] {n : ℕ}

theorem det_le {A : Matrix (Fin n) (Fin n) F} {c : ℝ} (h : ∀ a b, ‖A a b‖ ≤ c) : ‖A.det‖ ≤ c ^ n := by
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i⟩⟩
  · have : n = 0 := by rcases n with _ | m; rfl; exact (hn.false (0 : Fin (m + 1))).elim
    subst this; simp
  have c0 : 0 ≤ c := (norm_nonneg _).trans (h i i)
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg c0 n) fun σ _ => ?_
  have : ‖∏ i, A (σ i) i‖ ≤ c ^ n := by
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _).trans ?_
    simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e] <;> simpa using this

theorem inv_le (x : GL (Fin n) F) {c : ℝ} (c1 : 1 ≤ c) (h : ∀ a b, ‖x.val a b‖ ≤ c) (a b : Fin n) : ‖x⁻¹.val a b‖ ≤ ‖x.val.det‖⁻¹ * c ^ n := by
  rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, norm_mul, Ring.inverse_eq_inv', norm_inv]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (norm_nonneg _))
  rw [Matrix.adjugate_apply]
  refine det_le fun c d => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs
    · rw [norm_one]; exact c1
    · rw [norm_zero]; linarith
  · exact h _ _

example {k : Type} [Field k] [NumberField k] (v : Pl k) [ProperSpace (v.adicCompletion k)] (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] :
    OpensMeasurableSpace (Mx n (v.adicCompletion k)) ∧ IsFiniteMeasureOnCompacts (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => μ) := ⟨inferInstance, inferInstance⟩

end GeneralLinearForms.Proofs₂.LocalZetaFiniteSum
