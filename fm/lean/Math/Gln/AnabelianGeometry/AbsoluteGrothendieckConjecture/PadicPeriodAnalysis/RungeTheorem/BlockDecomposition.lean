import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.RungeTheorem.PolynomialDensity

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem

open Polynomial Filter Topology

noncomputable section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
  [∀ o, NormedAddCommGroup (V o)] [∀ o, NormedSpace K (V o)] [∀ o, IsUltrametricDist (V o)]

variable (K V) in
def blockProjection (o : ι) : (∀ o, V o) →L[K] (∀ o, V o) :=
  (ContinuousLinearMap.single K V o).comp (ContinuousLinearMap.proj o)

variable (K V) in
def weightedBlockSum (c : ι → ι → K) (A : (∀ o, V o) →L[K] (∀ o, V o)) : (∀ o, V o) →L[K] (∀ o, V o) :=
  ∑ o, ∑ o', c o o' • (blockProjection K V o' * A * blockProjection K V o)

theorem blockProjection_apply₂ (o : ι) (v : ∀ o, V o) : blockProjection K V o v = Pi.single o (v o) := rfl

theorem blockProjection_mul (o m : ι) :
    blockProjection K V o * blockProjection K V m = if o = m then blockProjection K V o else 0 := by
  ext v o'
  simp only [ContinuousLinearMap.mul_apply, blockProjection_apply₂]
  by_cases h : o = m
  · subst h; simp [blockProjection_apply₂]
  · simp only [h, if_false, ContinuousLinearMap.zero_apply]
    rw [Pi.single_eq_of_ne h]
    simp

theorem blockProjection_sum : ∑ o, blockProjection K V o = 1 := by
  ext1 v
  simp only [ContinuousLinearMap.sum_apply, blockProjection_apply₂, ContinuousLinearMap.one_apply]
  exact Finset.univ_sum_single v

theorem blockProjection_norm_apply (o : ι) (v : ∀ o, V o) : ‖blockProjection K V o v‖ ≤ ‖v‖ := by
  rw [blockProjection_apply₂, Pi.norm_single]
  exact norm_le_pi_norm v o

theorem blockProjection_norm (o : ι) : ‖blockProjection K V o‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]; exact blockProjection_norm_apply o v

theorem opNorm_finset_sum_le_of_forall_le {α : Type*} (s : Finset α) (A : α → (∀ o, V o) →L[K] (∀ o, V o)) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ a ∈ s, ‖A a‖ ≤ B) : ‖∑ a ∈ s, A a‖ ≤ B :=
  ContinuousLinearMap.opNorm_le_bound _ hB fun v => by
    rw [ContinuousLinearMap.sum_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hB (norm_nonneg v))
      fun a ha => (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (h a ha) (norm_nonneg _))

theorem op_add_le (A B : (∀ o, V o) →L[K] (∀ o, V o)) : ‖A + B‖ ≤ max ‖A‖ ‖B‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg _)) fun v => by
    rw [ContinuousLinearMap.add_apply, max_mul_of_nonneg _ _ (norm_nonneg v)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le_max (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _))

theorem op_sub_le (A B : (∀ o, V o) →L[K] (∀ o, V o)) : ‖A - B‖ ≤ max ‖A‖ ‖B‖ := by
  rw [sub_eq_add_neg]
  exact (op_add_le A (-B)).trans (by rw [norm_neg])

theorem weightedBlockSum_norm (c : ι → ι → K) (A : (∀ o, V o) →L[K] (∀ o, V o)) {κ : ℝ} (hκ : 0 ≤ κ)
    (hc : ∀ o o', ‖c o o'‖ ≤ κ) : ‖weightedBlockSum K V c A‖ ≤ κ * ‖A‖ := by
  have h0 : 0 ≤ κ * ‖A‖ := mul_nonneg hκ (norm_nonneg _)
  refine opNorm_finset_sum_le_of_forall_le _ _ h0 fun o _ => opNorm_finset_sum_le_of_forall_le _ _ h0 fun o' _ => ?_
  rw [norm_smul]
  refine mul_le_mul (hc o o') ?_ (norm_nonneg _) hκ
  calc ‖blockProjection K V o' * A * blockProjection K V o‖ ≤ ‖blockProjection K V o'‖ * ‖A‖ * ‖blockProjection K V o‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖A‖ * 1 := by
        gcongr
        · exact blockProjection_norm o'
        · exact blockProjection_norm o
    _ = ‖A‖ := by ring

theorem blockProjection_mul_weightedBlockSum_mul (c : ι → ι → K) (A : (∀ o, V o) →L[K] (∀ o, V o)) (b b' : ι) :
    blockProjection K V b' * weightedBlockSum K V c A * blockProjection K V b =
      c b b' • (blockProjection K V b' * A * blockProjection K V b) := by
  have key : ∀ o o', blockProjection K V b' * (c o o' • (blockProjection K V o' * A * blockProjection K V o)) *
      blockProjection K V b = if o = b then (if o' = b' then c b b' • (blockProjection K V b' * A *
        blockProjection K V b) else 0) else 0 := by
    intro o o'
    rw [mul_smul_comm, smul_mul_assoc,
      show blockProjection K V b' * (blockProjection K V o' * A * blockProjection K V o) * blockProjection K V b =
        (blockProjection K V b' * blockProjection K V o') * A * (blockProjection K V o * blockProjection K V b) by
        simp only [mul_assoc], blockProjection_mul, blockProjection_mul]
    by_cases h1 : o = b <;> by_cases h2 : o' = b'
    · subst h1; subst h2; simp
    · have : b' ≠ o' := Ne.symm h2
      simp [h1, h2, this]
    · subst h2; simp [h1]
    · have : b' ≠ o' := Ne.symm h2
      simp [h1, this]
  unfold weightedBlockSum
  rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul, key]
  simp

theorem weightedBlockSum_one (A : (∀ o, V o) →L[K] (∀ o, V o)) : weightedBlockSum K V (fun _ _ => 1) A = A := by
  unfold weightedBlockSum
  simp only [one_smul]
  conv_rhs => rw [← one_mul A, ← mul_one (1 * A), ← blockProjection_sum (K := K) (V := V)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]

theorem weightedBlockSum_add_coef (c d : ι → ι → K) (A : (∀ o, V o) →L[K] (∀ o, V o)) :
    weightedBlockSum K V c A + weightedBlockSum K V d A = weightedBlockSum K V (fun o o' => c o o' + d o o') A := by
  unfold weightedBlockSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun o' _ => ?_
  rw [add_smul]

theorem weightedBlockSum_sub (c : ι → ι → K) (A B : (∀ o, V o) →L[K] (∀ o, V o)) :
    weightedBlockSum K V c (A - B) = weightedBlockSum K V c A - weightedBlockSum K V c B := by
  unfold weightedBlockSum
  simp only [mul_sub, sub_mul, smul_sub, Finset.sum_sub_distrib]

theorem weightedBlockSum_neg (c : ι → ι → K) (A : (∀ o, V o) →L[K] (∀ o, V o)) :
    weightedBlockSum K V c (-A) = -weightedBlockSum K V c A := by
  unfold weightedBlockSum
  simp only [mul_neg, neg_mul, smul_neg, Finset.sum_neg_distrib]

theorem weightedBlockSum_blk (c d : ι → ι → K) (A : (∀ o, V o) →L[K] (∀ o, V o)) :
    weightedBlockSum K V d (weightedBlockSum K V c A) = weightedBlockSum K V (fun o o' => d o o' * c o o') A := by
  show ∑ o, ∑ o', d o o' • (blockProjection K V o' * weightedBlockSum K V c A * blockProjection K V o) = _
  simp_rw [blockProjection_mul_weightedBlockSum_mul, smul_smul]
  rfl

theorem weightedBlockSum_zero_coef (A : (∀ o, V o) →L[K] (∀ o, V o)) :
    weightedBlockSum K V (fun _ _ => 0) A = 0 := by
  unfold weightedBlockSum; simp

theorem weightedBlockSum_congr {c d : ι → ι → K} (h : ∀ o o', c o o' = d o o')
    (A : (∀ o, V o) →L[K] (∀ o, V o)) : weightedBlockSum K V c A = weightedBlockSum K V d A := by
  have : c = d := funext fun o => funext fun o' => h o o'
  rw [this]

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem
