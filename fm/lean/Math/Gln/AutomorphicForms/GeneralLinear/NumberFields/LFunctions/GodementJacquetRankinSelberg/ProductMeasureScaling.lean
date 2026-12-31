import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetRankinSelberg.Lemmas

open MeasureTheory Matrix Set
open scoped ENNReal NNReal

noncomputable section
namespace WeightedShifting.MatrixNormsChangeOfVariables

variable {K : Type} [NormedField K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

theorem cont_mulVec {ι : Type} [Fintype ι] (M : Matrix ι ι K) : Continuous (fun x : ι → K => M *ᵥ x) :=
  Continuous.matrix_mulVec continuous_const continuous_id

theorem diag_map {ι : Type} [Fintype ι] [DecidableEq ι] (μ : Measure K) [SigmaFinite μ]
    (hs : ∀ a : K, a ≠ 0 → μ.map (a * ·) = ENNReal.ofReal ‖a‖⁻¹ • μ) {D : ι → K} (h : det (diagonal D) ≠ 0) :
    ENNReal.ofReal ‖det (diagonal D)‖ • (Measure.pi fun _ : ι => μ).map (diagonal D *ᵥ ·) = Measure.pi fun _ => μ := by
  have hD : ∀ i, D i ≠ 0 := by
    intro i
    simp only [det_diagonal, Ne] at h
    exact Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i)
  refine (Measure.pi_eq fun s hs' => ?_).symm
  rw [Measure.smul_apply, Measure.map_apply (cont_mulVec _).measurable (MeasurableSet.univ_pi hs')]
  have e1 : ((diagonal D *ᵥ ·) ⁻¹' Set.pi univ s) = Set.pi univ fun i => (D i * ·) ⁻¹' s i := by
    ext f
    simp [mulVec_diagonal]
  have B : ∀ i, ENNReal.ofReal ‖D i‖ * μ ((D i * ·) ⁻¹' s i) = μ (s i) := by
    intro i
    rw [← Measure.map_apply (measurable_const_mul _) (hs' i), hs _ (hD i), Measure.smul_apply, smul_eq_mul,
      ← _root_.mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg _), mul_inv_cancel₀ (norm_ne_zero_iff.2 (hD i)),
      ENNReal.ofReal_one, _root_.one_mul]
  rw [e1, Measure.pi_pi, smul_eq_mul, det_diagonal, norm_prod,
    ENNReal.ofReal_prod_of_nonneg fun i _ => norm_nonneg (D i), ← Finset.prod_mul_distrib]
  simp only [B]

theorem diag_map' {ι : Type} [Fintype ι] [DecidableEq ι] (μ : Measure K) [SigmaFinite μ]
    (hs : ∀ a : K, a ≠ 0 → μ.map (a * ·) = ENNReal.ofReal ‖a‖⁻¹ • μ) {D : ι → K} (h : det (diagonal D) ≠ 0) :
    (Measure.pi fun _ : ι => μ).map (diagonal D *ᵥ ·) = ENNReal.ofReal ‖det (diagonal D)‖⁻¹ • Measure.pi fun _ => μ := by
  conv_rhs => rw [← diag_map μ hs h]
  have hp : 0 < ‖det (diagonal D)‖ := norm_pos_iff.2 h
  rw [smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.2 hp.le), inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one, one_smul]

theorem measurePreserving_transvection_mulVec {ι : Type} [Fintype ι] [DecidableEq ι] (μ : Measure K) [SigmaFinite μ] [μ.IsAddRightInvariant]
    (t : TransvectionStruct ι K) :
    MeasurePreserving (t.toMatrix *ᵥ ·) (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : ι => μ) := by
  have ht : Measurable (t.toMatrix *ᵥ ·) := (cont_mulVec _).measurable
  refine ⟨ht, ?_⟩
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have h2s : MeasurableSet (univ.pi s) := .pi countable_univ fun i _ ↦ hs i
  simp_rw [← Measure.pi_pi, ← lintegral_indicator_one h2s]
  rw [lintegral_map (measurable_one.indicator h2s) ht]
  refine lintegral_eq_of_lmarginal_eq {t.i} ((measurable_one.indicator h2s).comp ht)
    (measurable_one.indicator h2s) ?_
  simp_rw [lmarginal_singleton]
  ext x
  cases t with | mk t_i t_j t_hij t_c =>
  simp [transvection, add_mulVec, single_mulVec, t_hij.symm, ← Function.update_add,
    lintegral_add_right_eq_self (μ := μ) fun xᵢ ↦ indicator (univ.pi s) 1 (Function.update x t_i xᵢ)]

theorem vec_map {ι : Type} [Fintype ι] [DecidableEq ι] (μ : Measure K) [SigmaFinite μ] [μ.IsAddRightInvariant]
    (hs : ∀ a : K, a ≠ 0 → μ.map (a * ·) = ENNReal.ofReal ‖a‖⁻¹ • μ) (M : Matrix ι ι K) (hM : det M ≠ 0) :
    (Measure.pi fun _ : ι => μ).map (M *ᵥ ·) = ENNReal.ofReal ‖det M‖⁻¹ • Measure.pi fun _ => μ := by
  apply diagonal_transvection_induction_of_det_ne_zero _ M hM
  · intro D hD
    exact diag_map' μ hs hD
  · intro t
    rw [(measurePreserving_transvection_mulVec μ t).map_eq, TransvectionStruct.det, norm_one, inv_one, ENNReal.ofReal_one, one_smul]
  · intro A B hA hB IHA IHB
    have e : (fun x => (A * B) *ᵥ x) = (fun x => A *ᵥ x) ∘ (fun x => B *ᵥ x) := by
      funext x; simp [mulVec_mulVec]
    rw [e, ← Measure.map_map (cont_mulVec A).measurable (cont_mulVec B).measurable, IHB, map_smul' _ _ (cont_mulVec A).measurable, IHA,
      smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.2 (norm_nonneg _)), det_mul, norm_mul, _root_.mul_inv, mul_comm]

theorem rows_map {ι α : Type} [Fintype ι] [MeasurableSpace α] (ν : Measure α) [SigmaFinite ν] (f : α → α)
    (hf : Measurable f) (c : ℝ≥0) (h : ν.map f = c • ν) :
    (Measure.pi fun _ : ι => ν).map (fun x i => f (x i)) = c ^ Fintype.card ι • Measure.pi fun _ : ι => ν := by
  have hF : Measurable (fun (x : ι → α) i => f (x i)) := measurable_pi_iff.2 fun i => hf.comp (measurable_pi_apply i)
  have h1 : (Measure.pi fun _ : ι => ν).map (fun x i => f (x i)) = Measure.pi fun _ : ι => c • ν := by
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply hF (MeasurableSet.univ_pi hs)]
    have e : ((fun (x : ι → α) i => f (x i)) ⁻¹' Set.pi univ s) = Set.pi univ fun i => f ⁻¹' s i := by
      ext x; simp
    rw [e, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Measure.map_apply hf (hs i), h]
  rw [h1]
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, Measure.pi_pi]
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, ENNReal.coe_pow]

theorem perm_mp {α : Type} [Fintype α] (ν : Measure K) [SigmaFinite ν] (σ : Equiv.Perm (α × α)) :
    MeasurePreserving (fun (x : α → α → K) i k => x (σ (i, k)).1 (σ (i, k)).2) (Measure.pi fun _ : α => Measure.pi fun _ : α => ν)
      (Measure.pi fun _ : α => Measure.pi fun _ : α => ν) := by
  have hT : Measurable (fun (x : α → α → K) i k => x (σ (i, k)).1 (σ (i, k)).2) := by fun_prop
  refine ⟨hT, ?_⟩
  refine (Measure.pi_eq_generateFrom (C := fun _ => Set.pi univ '' Set.pi univ fun _ => {s : Set K | MeasurableSet s})
    (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
    (fun _ => Measure.FiniteSpanningSetsIn.pi fun _ => ν.toFiniteSpanningSetsIn) fun s hs => ?_).symm
  choose t ht hst using hs
  have hm : ∀ b a, MeasurableSet (t b a) := fun b a => ht b a (mem_univ a)
  have e : ((fun (x : α → α → K) i k => x (σ (i, k)).1 (σ (i, k)).2) ⁻¹' Set.pi univ s) =
      Set.pi univ fun a => Set.pi univ fun b => t (σ.symm (a, b)).1 (σ.symm (a, b)).2 := by
    ext x
    simp only [← hst, mem_preimage, mem_pi, mem_univ, forall_true_left]
    exact ⟨fun h a b => by simpa using h (σ.symm (a, b)).1 (σ.symm (a, b)).2, fun h i k => by simpa using h (σ (i, k)).1 (σ (i, k)).2⟩
  rw [Measure.map_apply hT (MeasurableSet.univ_pi fun b => by rw [← hst b]; exact MeasurableSet.univ_pi (hm b)), e,
    Measure.pi_pi]
  simp_rw [Measure.pi_pi, ← hst, Measure.pi_pi]
  rw [← Fintype.prod_prod_type', ← Fintype.prod_prod_type']
  exact Equiv.prod_comp σ.symm fun p => ν (t p.1 p.2)

end WeightedShifting.MatrixNormsChangeOfVariables
