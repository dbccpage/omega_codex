import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.DerivativeBound
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ContDiff
noncomputable section

namespace ArtinGaloisProofs.ArchimedeanLieRegularity
open ArtinGaloisProofs.ThetaRegularity
variable {N : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem contDiffOn_parametric_integral {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Y → E →L[ℝ] E} (hL : Continuous L) {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : ∀ y, ∀ x ∈ U, L y x ∈ V) (m : ℕ) :
    ∀ {a : E → ℂ} {c : Y → ℂ}, ContDiffOn ℝ ∞ a V → Continuous c →
      ContDiffOn ℝ m (fun x => ∫ y, a (L y x) * c y ∂μ) U := by
  have cL : Continuous fun p : E × Y => L p.2 p.1 := (hL.comp continuous_snd).clm_apply continuous_fst
  have intg : ∀ {F : Type} [NormedAddCommGroup F] {g : Y → F}, Continuous g → Integrable g μ := fun hg =>
    integrableOn_univ.1 (hg.continuousOn.integrableOn_compact isCompact_univ)
  have cV : ∀ {F : Type} [TopologicalSpace F] {g : E → F}, ContinuousOn g V → ∀ x ∈ U,
      Continuous fun y => g (L y x) := fun hg x hx =>
    hg.comp_continuous (hL.clm_apply continuous_const) (fun y => hUV y x hx)
  have key : ∀ {a : E → ℂ} {c : Y → ℂ}, ContDiffOn ℝ ∞ a V → Continuous c → ∀ x ∈ U,
      HasFDerivAt (fun x => ∫ y, a (L y x) * c y ∂μ) (∫ y, c y • (fderiv ℝ a (L y x)).comp (L y) ∂μ) x ∧
      Continuous fun y => c y • (fderiv ℝ a (L y x)).comp (L y) := fun {a c} ha hc x hx => by
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
    have hK : Metric.closedBall x (r / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith)).trans hrU
    have cfa : ContinuousOn (fderiv ℝ a) V := ha.continuousOn_fderiv_of_isOpen hV (by simp)
    have cF : ContinuousOn (fun p : E × Y => c p.2 • (fderiv ℝ a (L p.2 p.1)).comp (L p.2)) (U ×ˢ Set.univ) :=
      (hc.comp continuous_snd).continuousOn.smul
        ((cfa.comp cL.continuousOn fun p hp => hUV p.2 p.1 hp.1).clm_comp (hL.comp continuous_snd).continuousOn)
    obtain ⟨C, hC⟩ := ((isCompact_closedBall x (r / 2)).prod isCompact_univ).exists_bound_of_continuousOn
      (cF.mono (Set.prod_mono hK subset_rfl))
    have cFx : ∀ x' ∈ U, Continuous fun y => c y • (fderiv ℝ a (L y x')).comp (L y) := fun x' hx' =>
      continuousOn_univ.1 (cF.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y _ => ⟨hx', trivial⟩)
    have cG : ∀ x' ∈ U, Continuous fun y => a (L y x') * c y := fun x' hx' => (cV ha.continuousOn x' hx').mul hc
    refine ⟨hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (bound := fun _ => C)
      (F' := fun x y => c y • (fderiv ℝ a (L y x)).comp (L y)) (Metric.ball_mem_nhds x (half_pos hr))
      ?_ ?_ ?_ ?_ ?_ ?_, cFx x hx⟩
    · filter_upwards [hU.mem_nhds hx] with x' hx' using (intg (cG x' hx')).aestronglyMeasurable
    · exact intg (cG x hx)
    · exact (intg (cFx x hx)).aestronglyMeasurable
    · exact .of_forall fun y x' hx' => hC (x', y) ⟨Metric.ball_subset_closedBall hx', trivial⟩
    · exact integrable_const C
    · refine .of_forall fun y x' hx' => ?_
      have hx'U : x' ∈ U := hrU (Metric.ball_subset_ball (by linarith) hx')
      exact (((ha.differentiableOn (by simp)).differentiableAt
        (hV.mem_nhds (hUV y x' hx'U))).hasFDerivAt.comp x' (L y).hasFDerivAt).mul_const (c y)
  induction m with
  | zero =>
    intro a c ha hc
    exact contDiffOn_zero.2 fun x hx => (key ha hc x hx).1.continuousAt.continuousWithinAt
  | succ m ih =>
    intro a c ha hc
    let b := Module.finBasis ℝ E
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx => (key ha hc x hx).1.differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), ?_⟩
    refine contDiffOn_clm_apply.2 fun z => ?_
    have cc : ∀ i, Continuous fun y => ((b.repr (L y z) i : ℝ) : ℂ) * c y := fun i =>
      (Complex.continuous_ofReal.comp ((b.coord i).continuous_of_finiteDimensional.comp
        (hL.clm_apply continuous_const))).mul hc
    have da : ∀ i, ContDiffOn ℝ ∞ (fun x => fderiv ℝ a x (b i)) V := fun i =>
      (ha.fderiv_of_isOpen hV (by simp)).clm_apply contDiffOn_const
    refine (ContDiffOn.sum (s := Finset.univ) fun i _ => ih (da i) (cc i)).congr fun x hx => ?_
    rw [(key ha hc x hx).1.fderiv, ContinuousLinearMap.integral_apply (intg (key ha hc x hx).2),
      ← integral_finsetSum (f := fun i y => fderiv ℝ a (L y x) (b i) * (((b.repr (L y z) i : ℝ) : ℂ) * c y)) _
        fun i _ => intg ((cV (da i).continuousOn x hx).mul (cc i))]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    conv_lhs => rw [← b.sum_repr (L y z)]
    simp only [map_sum, map_smul, Finset.mul_sum, Complex.real_smul]
    exact Finset.sum_congr rfl fun i _ => by ring

instance borelSpace_orthogonalGroup (N : ℕ) : BorelSpace (Matrix.orthogonalGroup (Fin N) ℝ) := ⟨rfl⟩

theorem orthogonalGroup_entry_mul_self_le_one {A : Matrix (Fin N) (Fin N) ℝ} (hA : A ∈ Matrix.orthogonalGroup (Fin N) ℝ) (i j : Fin N) :
    A i j * A i j ≤ 1 := by
  have h : ∑ k, A i k * A i k = 1 := by
    have := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).1 hA) i) i
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
  rw [← h]
  exact Finset.single_le_sum (f := fun k => A i k * A i k) (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)

theorem orthogonalGroup_compactSpace : CompactSpace (Matrix.orthogonalGroup (Fin N) ℝ) := by
  refine isCompact_iff_compactSpace.1 (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
  · have : ((Matrix.orthogonalGroup (Fin N) ℝ : Set (Matrix (Fin N) (Fin N) ℝ))) = {A | A * Aᵀ = 1} := by
      ext A; exact Matrix.mem_orthogonalGroup_iff (Fin N) ℝ
    rw [this]
    exact isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose) continuous_const
  · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun A hA => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    have := orthogonalGroup_entry_mul_self_le_one hA i j
    rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith

theorem h90 (S : Matrix (Fin N) (Fin N) ℂ) (hS : S * S.map star = 1) :
    ∃ b : Matrix (Fin N) (Fin N) ℂ, IsUnit b.det ∧ b * S = b.map star := by
  let Sb := S.map star
  have hSb : Sb * S = 1 := mul_eq_one_comm.1 hS
  let M0 : Matrix (Fin N) (Fin N) ℂ := 1 + Sb
  let M1 : Matrix (Fin N) (Fin N) ℂ := Complex.I • (1 - Sb)
  let P : Polynomial ℂ := ((Polynomial.X : Polynomial ℂ) • M1.map Polynomial.C + M0.map Polynomial.C).det
  have hP : ∀ z : ℂ, P.eval z = (z • M1 + M0).det := fun z => by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [RingHom.mapMatrix_apply, Matrix.map_apply] <;> ring
  have hdetSb : Sb.det ≠ 0 := by
    intro h
    have := congrArg Matrix.det hSb
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hPI : P ≠ 0 := by
    intro h0
    have := hP Complex.I
    rw [h0, Polynomial.eval_zero] at this
    have e : Complex.I • M1 + M0 = (2 : ℂ) • Sb := by
      simp only [M1, M0, smul_smul, Complex.I_mul_I, smul_sub, neg_smul, one_smul]
      rw [two_smul]; abel
    rw [e, Matrix.det_smul] at this
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero) hdetSb this.symm
  obtain ⟨t, ht⟩ : ∃ t : ℝ, P.eval (t : ℂ) ≠ 0 := by
    by_contra hne
    push_neg at hne
    refine hPI (Polynomial.eq_zero_of_infinite_isRoot P ?_)
    exact (Set.infinite_range_of_injective Complex.ofReal_injective).mono
      (by rintro _ ⟨t, rfl⟩; exact hne t)
  refine ⟨(t : ℂ) • M1 + M0, isUnit_iff_ne_zero.2 (by rw [← hP]; exact ht), ?_⟩
  have l1 : ((t : ℂ) • M1 + M0) * S = S + 1 + (t : ℂ) • (Complex.I • (S - 1)) := by
    simp only [M1, M0, add_mul, smul_mul_assoc, sub_mul, one_mul, hSb]; abel
  have l2 : ((t : ℂ) • M1 + M0).map star = S + 1 + (t : ℂ) • (Complex.I • (S - 1)) := by
    ext i j
    simp only [M1, M0, Sb, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp <;> ring
  rw [l1, l2]
end ArtinGaloisProofs.ArchimedeanLieRegularity
