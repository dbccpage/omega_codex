import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetRankinSelberg.FirstColumnMatrices

open Matrix MeasureTheory Filter
open scoped Classical Topology

noncomputable section
namespace WeightedShifting.BoxZetaIntegral
open HoweGaussDecomposition

theorem slice {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {f : X × Y → ℂ} (hf : Integrable f (μ.prod ν))
    {S : Set Y} (hS : MeasurableSet S) (h0 : ν.real S ≠ 0) {g : X → ℂ} (h1 : ∀ y ∉ S, ∀ x, f (x, y) = 0)
    (h2 : ∀ y ∈ S, ∃ T : X ≃ᵐ X, MeasurePreserving T μ μ ∧ ∀ x, f (T x, y) = g x) : Integrable g μ ∧ ∫ z, f z ∂μ.prod ν = ν.real S * ∫ x, g x ∂μ := by
  constructor
  · obtain ⟨y, hy, hi⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (μ := ν) (s := S) (fun h => h0 (by simp [Measure.real, h])) (ae_restrict_of_ae hf.prod_left_ae)
    obtain ⟨T, hT, e⟩ := h2 y hy
    rw [← funext e]
    exact (hT.integrable_comp_emb T.measurableEmbedding).2 hi
  · have e (y) : ∫ x, f (x, y) ∂μ = S.indicator (fun _ => ∫ x, g x ∂μ) y := by
      by_cases hy : y ∈ S
      · obtain ⟨T, hT, e⟩ := h2 y hy
        rw [Set.indicator_of_mem hy, ← funext e]
        exact (hT.integral_comp' fun x => f (x, y)).symm
      · simp [hy, h1 y hy]
    rw [integral_prod_symm f hf]
    simp only [e]
    rw [integral_indicator hS, setIntegral_const, Complex.real_smul]

variable {F : Type} [NormedField F] {n : ℕ} [MeasurableSpace F] {μ : Measure F} {ψ : AddChar F ℂ} {δ e : Fˣ}

theorem split_vec [SigmaFinite μ] {p q : ℕ} (h : n = p + q) : ∃ T : (Fin p → F) × (Fin q → F) ≃ᵐ (Fin n → F), MeasurePreserving T ((vec μ p).prod (vec μ q)) (vec μ n) ∧
    ∀ a b, (∀ i : Fin p, T (a, b) ⟨i, by omega⟩ = a i) ∧ ∀ i : Fin q, T (a, b) ⟨p + i, by omega⟩ = b i := by
  subst h
  refine ⟨(MeasurableEquiv.sumPiEquivProdPi fun _ => F).symm.trans (MeasurableEquiv.piCongrLeft (fun _ => F) finSumFinEquiv),
    (measurePreserving_piCongrLeft (fun _ => μ) finSumFinEquiv).comp (measurePreserving_sumPiEquivProdPi_symm fun _ => μ), fun a b => ⟨fun i => ?_, fun i => ?_⟩⟩
  · exact Equiv.piCongrLeft_apply_apply (fun _ => F) finSumFinEquiv _ (.inl i)
  · exact Equiv.piCongrLeft_apply_apply (fun _ => F) finSumFinEquiv _ (.inr i)

theorem split_mat [SigmaFinite μ] (H : Basic (n + 1) μ ψ δ) : ∃ T : (Fin (n + 1) → F) × (Fin n → Fin (n + 1) → F) ≃ᵐ Mx (n + 1) F,
    MeasurePreserving T ((vec μ (n + 1)).prod (Measure.pi fun _ => vec μ (n + 1))) (mat μ (n + 1)) ∧
    ∀ c y i, T (c, y) i 0 = c i ∧ ∀ k : Fin n, T (c, y) i k.succ = y k i := by
  have h := H.perm (Equiv.prodComm _ _)
  have : SigmaFinite (vec μ (n + 1)) := by unfold vec; infer_instance
  let R : Mx (n + 1) F ≃ᵐ Mx (n + 1) F := ⟨⟨fun x i k => x k i, fun x i k => x k i, fun _ => rfl, fun _ => rfl⟩, h.measurable, h.measurable⟩
  refine ⟨(MeasurableEquiv.piFinSuccAbove (fun _ => Fin (n + 1) → F) 0).symm.trans R,
    h.comp (measurePreserving_piFinSuccAbove (fun _ => vec μ (n + 1)) 0).symm, fun c y i => ?_⟩
  have e (z) (i k) : ((MeasurableEquiv.piFinSuccAbove (fun _ => Fin (n + 1) → F) 0).symm.trans R) z i k = (MeasurableEquiv.piFinSuccAbove (fun _ => Fin (n + 1) → F) 0).symm z k i := rfl
  simp only [e]
  simp [MeasurableEquiv.piFinSuccAbove]

variable [BorelSpace F]
theorem real_ball (H : IsSelfDual μ ψ δ) (b : F) (d : ℤ) : (μ (Metric.closedBall b (radius δ e d))).toReal = radius δ e d / √‖δ.val‖ := by
  have := H.haar
  rw [Measure.addHaar_closedBall_center, radius_eq, ← H.ball, Measure.real]
  congr 2; ext; simp

theorem prod_vol (n : ℕ) : ∏ k : Fin n, ∏ i : Fin (n + 1), radius δ e (k.succ.val - i.val) / √‖δ.val‖ = 1 := by
  have hδ := norm_pos_iff.2 δ.ne_zero
  refine (pow_eq_one_iff_of_nonneg (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => div_nonneg (radius_pos _).le (Real.sqrt_nonneg _)) two_ne_zero).1 ?_
  rw [sq]
  nth_rewrite 1 [← Equiv.prod_comp Fin.revPerm]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun k _ => ?_
  nth_rewrite 1 [← Equiv.prod_comp Fin.revPerm]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [div_mul_div_comm, radius_mul, Real.mul_self_sqrt hδ.le, div_eq_one_iff_eq hδ.ne']
  refine Eq.trans (congrArg (fun d => ‖e.val‖ * radius δ e d) ?_) radius_one
  simp only [Fin.revPerm_apply, Fin.val_succ, Fin.val_rev]
  omega

theorem lin_equiv [ProperSpace F] (H : Basic n μ ψ δ) {u : Mx n F} (hu : (of u).det = 1) :
    ∃ T : (Fin n → F) ≃ᵐ (Fin n → F), MeasurePreserving T (vec μ n) (vec μ n) ∧ ∀ c, T c = of u *ᵥ c := by
  have m (x : Matrix (Fin n) (Fin n) F) : Measurable (x *ᵥ ·) := (continuous_const.matrix_mulVec continuous_id).measurable
  have h : IsUnit (of u).det := by simp [hu]
  exact ⟨⟨⟨(of u *ᵥ ·), ((of u)⁻¹ *ᵥ ·), fun c => by simp [Matrix.nonsing_inv_mul _ h], fun c => by simp [Matrix.mul_nonsing_inv _ h]⟩, m _, m _⟩,
    ⟨m _, by simpa [hu] using (H.lin u h.ne_zero).1⟩, fun _ => rfl⟩

end WeightedShifting.BoxZetaIntegral
