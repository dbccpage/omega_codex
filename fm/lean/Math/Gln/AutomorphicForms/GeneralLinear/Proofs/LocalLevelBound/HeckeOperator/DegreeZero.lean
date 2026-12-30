import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalLevelBound.HeckeOperator.NegativeDegree

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalLevelBoundWhittakerSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalLevelBound
open GeneralLinearForms.Proofs₂.WhittakerSupportBound (el elementary_apply unipotent_elementary superdiagonal_diagonal_conj_elementary)
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion (norm_sum_le_adicCompletion₂ norm_mul_entry_le₃ nrm_unif upperLeftEmbedding_diagonal_zpow ex diagonal_conj_apply₄ unipotent_diagonal_conj₂ q_gt)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {m : ℕ}
open GeneralLinearForms.Proofs₂.LocalZetaFiniteSum (cut_eq unit_of det_le inv_le)
open GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral (norm_matrix_le_iff_entries)
open GeneralLinearForms.Proofs₂.DeepTwistGaussSums (det_near nrm_one)

def UnimodularRowCongruenceSet (v : Pl k) (m : ℕ) (t : v.adicCompletion k) : Set (Mx (m + 1) (v.adicCompletion k)) := {x | (‖x‖ ≤ 1 ∧ Row v t x) ∧ ‖(of x).det‖ = 1}

theorem isClosed_SS (t : v.adicCompletion k) : IsClosed (UnimodularRowCongruenceSet v m t) := by
  have h1 : IsClosed {x : Mx (m + 1) (v.adicCompletion k) | ‖x‖ ≤ 1} := isClosed_le continuous_norm continuous_const
  have h2 : IsClosed {x : Mx (m + 1) (v.adicCompletion k) | Row v t x} := by
    unfold Row
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun b => isClosed_le (by fun_prop) continuous_const
  have h3 : IsClosed {x : Mx (m + 1) (v.adicCompletion k) | ‖(of x).det‖ = 1} :=
    isClosed_eq (continuous_norm.comp (Continuous.matrix_det (A := fun x : Mx (m + 1) (v.adicCompletion k) => of x) continuous_id')) continuous_const
  exact (h1.inter h2).inter h3

theorem ball_one_subset_SS (hb : St_bas) {t : v.adicCompletion k} (t0 : t ≠ 0) (ht : ‖t‖ < 1) :
    Metric.ball (of.symm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (v.adicCompletion k)) : Mx (m + 1) (v.adicCompletion k)) ‖t‖ ⊆ UnimodularRowCongruenceSet v m t := by
  intro x hx
  have h : ∀ a b, ‖x a b - (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (v.adicCompletion k)) a b‖ ≤ ‖t‖ := fun a b =>
    (norm_matrix_le_iff_entries (x - of.symm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (v.adicCompletion k))) _ (norm_nonneg _)).1 (mem_ball_iff_norm.1 hx).le a b
  refine ⟨⟨(norm_matrix_le_iff_entries _ _ zero_le_one).2 fun a b => ?_, fun b => ?_⟩, ?_⟩
  · have e : x a b = (x a b - (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (v.adicCompletion k)) a b) + (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (v.adicCompletion k)) a b := by ring
    rw [e]
    refine (((hb k).nrm v _).2.2 _).2.trans (max_le ((h a b).trans ht.le) ?_)
    rw [Matrix.one_apply]; split_ifs <;> simp
  · have := h (Fin.last m) b
    rw [Matrix.one_apply] at this
    simpa only [eq_comm] using this
  · exact nrm_one _ ((det_near (hb k) v t t0 ht.le x h).trans_lt ht)

theorem integralOperator_degree_zero_eq_mul (hb : St_bas) (hc : St_cmp) (hlc : GodementJacquet.AdicCompletionProperMeasure) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {t : v.adicCompletion k} (t0 : t ≠ 0) (ht : ‖t‖ < 1) :
    ∃ V : ℝ, 0 < V ∧ ∀ (H : Type) [Group H] (j : GL (Fin (m + 1)) (v.adicCompletion k) →* H) (Φ : H → ℂ), IsFixedByLastRowCongruence v t j Φ → ∀ g, LocalMatrixIntegral μ j (restrictToDetValuation 0 (IR v t)) Φ g = V * Φ g := by
  have : ProperSpace (v.adicCompletion k) := (hlc k v).1
  have fm : IsFiniteMeasureOnCompacts (muM μ (m + 1) (m + 1)) := by unfold muM; infer_instance
  have op : (muM μ (m + 1) (m + 1)).IsOpenPosMeasure := by
    unfold muM
    have a3 : (Measure.pi fun _ : Fin (m + 1) => μ).IsOpenPosMeasure := inferInstance
    have a4 : SigmaFinite (Measure.pi fun _ : Fin (m + 1) => μ) := inferInstance
    infer_instance
  refine ⟨(muM μ (m + 1) (m + 1)).real (UnimodularRowCongruenceSet v m t), ?_, fun H _ j Φ hΦ g => ?_⟩
  · refine ENNReal.toReal_pos ?_ ?_
    · exact ((Metric.measure_ball_pos _ _ (norm_pos_iff.2 t0)).trans_le (measure_mono (ball_one_subset_SS hb t0 ht))).ne'
    · refine ((measure_mono fun x hx => ?_).trans_lt (isCompact_closedBall (0 : Mx (m + 1) (v.adicCompletion k)) 1).measure_lt_top).ne
      exact mem_closedBall_zero_iff.2 hx.1.1
  · unfold LocalMatrixIntegral
    have e : ∀ x, ex0 (fun y => Φ (g * j y)) x * restrictToDetValuation 0 (IR v t) x = (((UnimodularRowCongruenceSet v m t).indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ) * Φ g := fun x => by
      rw [cut_eq (hb k), neg_zero, zpow_zero]
      by_cases hx : x ∈ UnimodularRowCongruenceSet v m t
      · rw [Set.indicator_of_mem hx, if_pos hx.2]
        unfold IR ex0
        have hu := unit_of x one_pos hx.2
        rw [if_pos hx.1, dif_pos hu, mul_one, Complex.ofReal_one, one_mul]
        refine hΦ hu.unit (((hc k (m + 1)).ko v _).2 fun a b => ⟨(norm_matrix_le_iff_entries _ _ zero_le_one).1 hx.1.1 a b, ?_⟩) hx.1.2 g
        have := inv_le hu.unit le_rfl ((norm_matrix_le_iff_entries _ _ zero_le_one).1 hx.1.1) a b
        have hd : ‖hu.unit.val.det‖ = 1 := hx.2
        rwa [hd, inv_one, one_pow, mul_one] at this
      · rw [Set.indicator_of_notMem hx, Complex.ofReal_zero, zero_mul]
        split_ifs with h
        · unfold IR
          rw [if_neg fun h' => hx ⟨h', h⟩, mul_zero]
        · rw [mul_zero]
    simp only [e]
    rw [integral_mul_const, integral_complex_ofReal, integral_indicator (isClosed_SS t).measurableSet]
    simp
