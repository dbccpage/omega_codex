import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.RungeTheorem.FixedPoint

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem

open Polynomial Filter Topology

noncomputable section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
  [∀ o, NormedAddCommGroup (V o)] [∀ o, NormedSpace K (V o)] [∀ o, IsUltrametricDist (V o)]

def memDiscBlockSum (γ : ι → K) (μ : ℝ) (o : ι) (w : ∀ o, V o) : Prop :=
  ∀ o', μ < ‖γ o - γ o'‖ → w o' = 0

section blocks

variable (γ : ι → K) {μ : ℝ} (hμ : 0 < μ)
include hμ

theorem memDiscBlockSum_single (o : ι) (x : V o) : memDiscBlockSum γ μ o (Pi.single o x) := by
  intro o' h
  have : o' ≠ o := by
    rintro rfl
    rw [sub_self, norm_zero] at h
    exact absurd h (not_lt.2 hμ.le)
  exact Pi.single_eq_of_ne this x

theorem memDiscBlockSum_Z (Z : (∀ o, V o) →L[K] (∀ o, V o)) (hZ : weightedBlockSum K V (offDiagonalBlockCoeff γ μ) Z = 0)
    (o : ι) (w : ∀ o, V o) (hw : memDiscBlockSum γ μ o w) : memDiscBlockSum γ μ o (Z w) := by
  have hZZ : Z = weightedBlockSum K V (diagonalBlockCoeff γ μ) Z := by
    have := diagonalPart_add_offDiagonalPart (K := K) (V := V) γ hμ Z
    rw [hZ, add_zero] at this
    exact this.symm
  intro o' ho'
  rw [hZZ]
  unfold weightedBlockSum
  simp only [ContinuousLinearMap.sum_apply, Finset.sum_apply, ContinuousLinearMap.smul_apply,
    Pi.smul_apply, ContinuousLinearMap.mul_apply, blockProjection_apply₂]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun a' _ => ?_
  by_cases ha' : o' = a'
  · subst ha'
    rw [Pi.single_eq_same]
    by_cases hr : ‖γ a - γ o'‖ ≤ μ
    · have hwa : w a = 0 := by
        refine hw a ?_
        by_contra hcon
        exact absurd (norm_center_sub_le_trans γ (not_lt.1 hcon) hr) (not_le.2 ho')
      rw [hwa, Pi.single_zero, map_zero, Pi.zero_apply, smul_zero]
    · simp [diagonalBlockCoeff, hr]
  · rw [Pi.single_eq_of_ne ha', smul_zero]

theorem memDiscBlockSum_A (Z : (∀ o, V o) →L[K] (∀ o, V o)) (hZ : weightedBlockSum K V (offDiagonalBlockCoeff γ μ) Z = 0)
    (hZn : ‖Z‖ ≤ μ) (o : ι) (u : ∀ o, V o) (hu : memDiscBlockSum γ μ o u) :
    memDiscBlockSum γ μ o ((diagonalScalarOperator γ V + Z - algebraMap K _ (γ o)) u) ∧
      ‖(diagonalScalarOperator γ V + Z - algebraMap K _ (γ o)) u‖ ≤ μ * ‖u‖ := by
  have hsplit : (diagonalScalarOperator γ V + Z - algebraMap K _ (γ o)) u =
      (fun o' => (γ o' - γ o) • u o') + Z u := by
    funext o'
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, diagonalScalarOperator_apply,
      sub_smul]
    abel
  have hZu := memDiscBlockSum_Z γ hμ Z hZ o u hu
  refine ⟨fun o' ho' => ?_, ?_⟩
  · rw [hsplit, Pi.add_apply, hZu o' ho', hu o' ho', smul_zero, add_zero]
  · rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (pi_norm_le_iff_of_nonneg (mul_nonneg hμ.le (norm_nonneg u))).2 fun o' => ?_
      by_cases hr : ‖γ o - γ o'‖ ≤ μ
      · rw [norm_smul, norm_sub_rev]
        exact mul_le_mul hr (norm_le_pi_norm u o') (norm_nonneg _) hμ.le
      · rw [hu o' (not_le.1 hr), smul_zero, norm_zero]
        exact mul_nonneg hμ.le (norm_nonneg u)
    · exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hZn (norm_nonneg u))

theorem discGaussNorm_bound_block (Z : (∀ o, V o) →L[K] (∀ o, V o))
    (hZ : weightedBlockSum K V (offDiagonalBlockCoeff γ μ) Z = 0) (hZn : ‖Z‖ ≤ μ) (o : ι) (u : ∀ o, V o)
    (hu : memDiscBlockSum γ μ o u) (P : K[X]) :
    ‖aeval (diagonalScalarOperator γ V + Z) P u‖ ≤ discGaussNorm (γ o) μ P * ‖u‖ := by
  set A := diagonalScalarOperator γ V + Z - algebraMap K _ (γ o) with hA
  have hpow : ∀ n : ℕ, memDiscBlockSum γ μ o ((A ^ n) u) ∧ ‖(A ^ n) u‖ ≤ μ ^ n * ‖u‖ := by
    intro n
    induction n with
    | zero => simpa using hu
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply]
      obtain ⟨h1, h2⟩ := memDiscBlockSum_A γ hμ Z hZ hZn o _ ih.1
      refine ⟨h1, h2.trans ?_⟩
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih.2 hμ.le
  have hT : diagonalScalarOperator γ V + Z = A + algebraMap K _ (γ o) := by rw [hA, sub_add_cancel]
  have hcomp : aeval (diagonalScalarOperator γ V + Z) P = aeval A (P.comp (X + Polynomial.C (γ o))) := by
    rw [aeval_comp, hT]
    simp
  rw [hcomp, aeval_eq_sum_range, ContinuousLinearMap.sum_apply]
  have hG0 : 0 ≤ discGaussNorm (γ o) μ P * ‖u‖ :=
    mul_nonneg (discGaussNorm_nonneg₃ hμ _ _) (norm_nonneg _)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hG0 fun i _ => ?_
  rw [ContinuousLinearMap.smul_apply, norm_smul]
  have hle := (P.comp (X + Polynomial.C (γ o))).le_gaussNorm (NormedField.toAbsoluteValue K) hμ.le i
  calc ‖(P.comp (X + Polynomial.C (γ o))).coeff i‖ * ‖(A ^ i) u‖
      ≤ ‖(P.comp (X + Polynomial.C (γ o))).coeff i‖ * (μ ^ i * ‖u‖) :=
        mul_le_mul_of_nonneg_left (hpow i).2 (norm_nonneg _)
    _ = (‖(P.comp (X + Polynomial.C (γ o))).coeff i‖ * μ ^ i) * ‖u‖ := by ring
    _ ≤ discGaussNorm (γ o) μ P * ‖u‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)

theorem acts_T (Z : (∀ o, V o) →L[K] (∀ o, V o)) (hZ : weightedBlockSum K V (offDiagonalBlockCoeff γ μ) Z = 0)
    (hZn : ‖Z‖ ≤ μ) (P : K[X]) (M : ℝ) (hM : 0 ≤ M) (hPM : ∀ j, discGaussNorm (γ j) μ P ≤ M) :
    ‖aeval (diagonalScalarOperator γ V + Z) P‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v => ?_
  have hv : v = ∑ o, blockProjection K V o v := by
    rw [← ContinuousLinearMap.sum_apply, blockProjection_sum, ContinuousLinearMap.one_apply]
  rw [hv, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hM (norm_nonneg _))
    fun o _ => ?_
  have hb : memDiscBlockSum γ μ o (blockProjection K V o v) := by
    rw [blockProjection_apply₂]; exact memDiscBlockSum_single γ hμ o (v o)
  refine (discGaussNorm_bound_block γ hμ Z hZ hZn o _ hb P).trans ?_
  rw [← hv]
  exact mul_le_mul (hPM o) (blockProjection_norm_apply o v) (norm_nonneg _) hM

end blocks

universe u v w

theorem discBlockDiagonalization_proof (K : Type u) [NontriviallyNormedField K] : discBlockDiagonalization.{u, v, w} K := by
  intro _ ι _ _ V _ _ _ _ γ μ Ps hμ hPs
  obtain ⟨κ, hκ0, hκ1, hκ⟩ := exists_bound_adjointInverseBlockCoeff γ hμ
  obtain ⟨Y, hY, hfix⟩ := exists_fixedPoint_blockDiagonalizingMap γ hμ Ps hPs hκ0 hκ1 hκ
  have hq0 : 0 ≤ κ * μ := mul_nonneg hκ0 hμ.le
  set W := Ps + Ps * Y with hWdef
  set Z := weightedBlockSum K V (diagonalBlockCoeff γ μ) W with hZdef
  have hDg : ∀ A : (∀ o, V o) →L[K] (∀ o, V o), ‖weightedBlockSum K V (diagonalBlockCoeff γ μ) A‖ ≤ ‖A‖ := by
    intro A
    have := weightedBlockSum_norm (K := K) (V := V) (diagonalBlockCoeff γ μ) A zero_le_one (diagonalBlockCoeff_norm γ hμ)
    rwa [one_mul] at this
  have hZn : ‖Z‖ ≤ μ := by
    refine (hDg W).trans ((op_add_le _ _).trans (max_le hPs ?_))
    calc ‖Ps * Y‖ ≤ μ * 1 := opNorm_mul_le_mul_of_le _ _ hPs (hY.trans hκ1.le)
      _ = μ := mul_one μ
  have hOfZ : weightedBlockSum K V (offDiagonalBlockCoeff γ μ) Z = 0 := offDiagonalPart_diagonalPart_eq_zero γ hμ W
  have hfix' : -(weightedBlockSum K V (adjointInverseBlockCoeff γ μ) (W - Y * Z)) = Y := hfix
  have hDgY : weightedBlockSum K V (diagonalBlockCoeff γ μ) Y = 0 := by
    rw [← hfix', weightedBlockSum_neg, diagonalPart_adjointInverse_eq_zero γ hμ, neg_zero]
  have hyp130 := diagonalPart_mul_eq_zero γ hμ Y Z hDgY hOfZ
  have hoffDiagBlockSum : weightedBlockSum K V (offDiagonalBlockCoeff γ μ) (Y * Z) = Y * Z := by
    have := diagonalPart_add_offDiagonalPart (K := K) (V := V) γ hμ (Y * Z)
    rwa [hyp130, zero_add] at this
  have hcomm : diagonalScalarOperator γ V * Y - Y * diagonalScalarOperator γ V =
      -(weightedBlockSum K V (offDiagonalBlockCoeff γ μ) (W - Y * Z)) := by
    rw [← diagonalScalarOperator_comm_lin γ hμ (W - Y * Z)]
    conv_lhs => rw [← hfix']
    noncomm_ring
  have hOfB : weightedBlockSum K V (offDiagonalBlockCoeff γ μ) (W - Y * Z) = weightedBlockSum K V (offDiagonalBlockCoeff γ μ) W - Y * Z := by
    rw [weightedBlockSum_sub, hoffDiagBlockSum]
  have hWsplit : W = Z + weightedBlockSum K V (offDiagonalBlockCoeff γ μ) W := (diagonalPart_add_offDiagonalPart γ hμ W).symm
  have h1 : diagonalScalarOperator γ V * Y = -(weightedBlockSum K V (offDiagonalBlockCoeff γ μ) W - Y * Z) + Y * diagonalScalarOperator γ V := by
    rw [← hOfB, ← hcomm]; abel
  have hconj : (diagonalScalarOperator γ V + Ps) * (1 + Y) = (1 + Y) * (diagonalScalarOperator γ V + Z) := by
    calc (diagonalScalarOperator γ V + Ps) * (1 + Y) = diagonalScalarOperator γ V + diagonalScalarOperator γ V * Y + W := by
          rw [hWdef]; noncomm_ring
      _ = diagonalScalarOperator γ V + (-(weightedBlockSum K V (offDiagonalBlockCoeff γ μ) W - Y * Z) + Y * diagonalScalarOperator γ V) +
          (Z + weightedBlockSum K V (offDiagonalBlockCoeff γ μ) W) := by rw [h1, ← hWsplit]
      _ = (1 + Y) * (diagonalScalarOperator γ V + Z) := by noncomm_ring
  have hY1 : ‖-Y‖ < 1 := by rw [norm_neg]; exact hY.trans_lt hκ1
  set U := Units.oneSub (-Y) hY1 with hU
  have hUval : (U : (∀ o, V o) →L[K] (∀ o, V o)) = 1 + Y := by
    rw [hU, Units.val_oneSub, sub_neg_eq_add]
  have hna : diagonalScalarOperator γ V + Ps = (U : (∀ o, V o) →L[K] (∀ o, V o)) * (diagonalScalarOperator γ V + Z) *
      ((U⁻¹ : ((∀ o, V o) →L[K] (∀ o, V o))ˣ) : (∀ o, V o) →L[K] (∀ o, V o)) := by
    rw [← Units.mul_inv_cancel_right (diagonalScalarOperator γ V + Ps) U, hUval, hconj, ← hUval]
  have hPinnedActionLeadingPart : discUnionAlgebraActs γ μ (diagonalScalarOperator γ V + Ps) := by
    refine ⟨‖(U : (∀ o, V o) →L[K] (∀ o, V o))‖ *
      ‖((U⁻¹ : ((∀ o, V o) →L[K] (∀ o, V o))ˣ) : (∀ o, V o) →L[K] (∀ o, V o))‖, fun P M hPM => ?_⟩
    by_cases hM : 0 ≤ M
    · rw [hna, aeval_units_conj]
      have hT := acts_T γ hμ Z hOfZ hZn P M hM hPM
      calc ‖(U : (∀ o, V o) →L[K] (∀ o, V o)) * aeval (diagonalScalarOperator γ V + Z) P *
            ((U⁻¹ : ((∀ o, V o) →L[K] (∀ o, V o))ˣ) : (∀ o, V o) →L[K] (∀ o, V o))‖
          ≤ ‖(U : (∀ o, V o) →L[K] (∀ o, V o))‖ * ‖aeval (diagonalScalarOperator γ V + Z) P‖ *
            ‖((U⁻¹ : ((∀ o, V o) →L[K] (∀ o, V o))ˣ) : (∀ o, V o) →L[K] (∀ o, V o))‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ ‖(U : (∀ o, V o) →L[K] (∀ o, V o))‖ * M *
            ‖((U⁻¹ : ((∀ o, V o) →L[K] (∀ o, V o))ˣ) : (∀ o, V o) →L[K] (∀ o, V o))‖ := by
            gcongr
        _ = _ := by ring
    · have : IsEmpty ι := ⟨fun j => hM ((discGaussNorm_nonneg₃ hμ _ _).trans (hPM j))⟩
      have h0 : ∀ A : (∀ o, V o) →L[K] (∀ o, V o), A = 0 := fun A =>
        ContinuousLinearMap.ext fun v => Subsingleton.elim _ _
      rw [h0 (aeval (diagonalScalarOperator γ V + Ps) P), h0 (U : (∀ o, V o) →L[K] (∀ o, V o))]
      simp
  refine ⟨hPinnedActionLeadingPart, κ * μ, hq0, hκ1, Y, Z, hY, hZn, fun o o' x h => ?_, hconj⟩
  exact memDiscBlockSum_Z γ hμ Z hOfZ o _ (memDiscBlockSum_single γ hμ o x) o' h

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem
