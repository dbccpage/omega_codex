import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.RungeTheorem.DiagonalParts

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem

open Polynomial Filter Topology

noncomputable section

theorem aeval_units_conj {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A] (u : Aˣ) (x : A)
    (P : R[X]) : aeval ((u : A) * x * ↑u⁻¹) P = (u : A) * aeval x P * ↑u⁻¹ := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range]
  simp_rw [Units.conj_pow]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc]

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
  [∀ o, NormedAddCommGroup (V o)] [∀ o, NormedSpace K (V o)] [∀ o, IsUltrametricDist (V o)]

section fp

variable (γ : ι → K) {μ : ℝ} (hμ : 0 < μ)
include hμ

theorem exists_bound_adjointInverseBlockCoeff : ∃ κ : ℝ, 0 ≤ κ ∧ κ * μ < 1 ∧ ∀ o o', ‖adjointInverseBlockCoeff γ μ o o'‖ ≤ κ := by
  classical
  set T := (Finset.univ : Finset (ι × ι)).filter (fun p => μ < ‖γ p.1 - γ p.2‖) with hT
  by_cases hne : T.Nonempty
  · obtain ⟨p, hp, hmax⟩ := T.exists_max_image (fun p => ‖γ p.1 - γ p.2‖⁻¹) hne
    have hp' : μ < ‖γ p.1 - γ p.2‖ := (Finset.mem_filter.1 hp).2
    have hd0 : 0 < ‖γ p.1 - γ p.2‖ := hμ.trans hp'
    refine ⟨‖γ p.1 - γ p.2‖⁻¹, inv_nonneg.2 hd0.le, ?_, fun o o' => ?_⟩
    · rw [inv_mul_eq_div, div_lt_one hd0]; exact hp'
    · simp only [adjointInverseBlockCoeff]
      split_ifs with h
      · rw [norm_zero]; exact inv_nonneg.2 hd0.le
      · rw [norm_inv, norm_sub_rev]
        exact hmax (o, o') (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 h⟩)
  · refine ⟨0, le_rfl, by rw [zero_mul]; exact one_pos, fun o o' => ?_⟩
    simp only [adjointInverseBlockCoeff]
    split_ifs with h
    · rw [norm_zero]
    · exact absurd ⟨(o, o'), Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 h⟩⟩ hne

theorem diagonalBlockCoeff_norm (o o' : ι) : ‖diagonalBlockCoeff γ μ o o'‖ ≤ 1 := by
  simp only [diagonalBlockCoeff]; split_ifs <;> simp

def blockDiagonalizingMap (γ : ι → K) (μ : ℝ) (Ps Y : (∀ o, V o) →L[K] (∀ o, V o)) :
    (∀ o, V o) →L[K] (∀ o, V o) :=
  -(weightedBlockSum K V (adjointInverseBlockCoeff γ μ) ((Ps + Ps * Y) - Y * weightedBlockSum K V (diagonalBlockCoeff γ μ) (Ps + Ps * Y)))

omit hμ in
theorem opNorm_mul_le_mul_of_le (A B : (∀ o, V o) →L[K] (∀ o, V o)) {a b : ℝ} (ha : ‖A‖ ≤ a)
    (hb : ‖B‖ ≤ b) : ‖A * B‖ ≤ a * b :=
  (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem exists_fixedPoint_blockDiagonalizingMap [∀ o, CompleteSpace (V o)] (Ps : (∀ o, V o) →L[K] (∀ o, V o)) (hPs : ‖Ps‖ ≤ μ) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ1 : κ * μ < 1) (hκ : ∀ o o', ‖adjointInverseBlockCoeff γ μ o o'‖ ≤ κ) :
    ∃ Y : (∀ o, V o) →L[K] (∀ o, V o), ‖Y‖ ≤ κ * μ ∧ blockDiagonalizingMap γ μ Ps Y = Y := by
  set q := κ * μ with hq
  have hq0 : 0 ≤ q := mul_nonneg hκ0 hμ.le
  have hW : ∀ Y : (∀ o, V o) →L[K] (∀ o, V o), ‖Y‖ ≤ q → ‖Ps + Ps * Y‖ ≤ μ := by
    intro Y hY
    refine (op_add_le _ _).trans (max_le hPs ?_)
    calc ‖Ps * Y‖ ≤ μ * 1 := opNorm_mul_le_mul_of_le _ _ hPs (hY.trans hκ1.le)
      _ = μ := mul_one μ
  have hDg : ∀ A : (∀ o, V o) →L[K] (∀ o, V o), ‖weightedBlockSum K V (diagonalBlockCoeff γ μ) A‖ ≤ ‖A‖ := by
    intro A
    have := weightedBlockSum_norm (K := K) (V := V) (diagonalBlockCoeff γ μ) A zero_le_one (diagonalBlockCoeff_norm γ hμ)
    rwa [one_mul] at this
  have hmaps : Set.MapsTo (blockDiagonalizingMap γ μ Ps) (Metric.closedBall 0 q) (Metric.closedBall 0 q) := by
    intro Y hY
    rw [Metric.mem_closedBall, dist_zero_right] at hY ⊢
    unfold blockDiagonalizingMap
    rw [norm_neg]
    refine (weightedBlockSum_norm _ _ hκ0 hκ).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hκ0
    refine (op_sub_le _ _).trans (max_le (hW Y hY) ?_)
    calc ‖Y * weightedBlockSum K V (diagonalBlockCoeff γ μ) (Ps + Ps * Y)‖ ≤ 1 * μ :=
          opNorm_mul_le_mul_of_le _ _ (hY.trans hκ1.le) ((hDg _).trans (hW Y hY))
      _ = μ := one_mul μ
  have hlip : ∀ Y Y' : (∀ o, V o) →L[K] (∀ o, V o), ‖Y‖ ≤ q → ‖Y'‖ ≤ q →
      ‖blockDiagonalizingMap γ μ Ps Y - blockDiagonalizingMap γ μ Ps Y'‖ ≤ q * ‖Y - Y'‖ := by
    intro Y Y' hY hY'
    have hdiff : blockDiagonalizingMap γ μ Ps Y - blockDiagonalizingMap γ μ Ps Y' =
        -(weightedBlockSum K V (adjointInverseBlockCoeff γ μ) ((Ps + Ps * Y - Y * weightedBlockSum K V (diagonalBlockCoeff γ μ) (Ps + Ps * Y))
          - (Ps + Ps * Y' - Y' * weightedBlockSum K V (diagonalBlockCoeff γ μ) (Ps + Ps * Y')))) := by
      unfold blockDiagonalizingMap
      simp only [weightedBlockSum_sub]
      abel
    set Z := weightedBlockSum K V (diagonalBlockCoeff γ μ) (Ps + Ps * Y)
    set Z' := weightedBlockSum K V (diagonalBlockCoeff γ μ) (Ps + Ps * Y')
    have hZ : ‖Z‖ ≤ μ := (hDg _).trans (hW Y hY)
    have hPsY : ‖Ps * (Y - Y')‖ ≤ μ * ‖Y - Y'‖ := opNorm_mul_le_mul_of_le _ _ hPs le_rfl
    have hZZ : ‖Z - Z'‖ ≤ μ * ‖Y - Y'‖ := by
      rw [← weightedBlockSum_sub]
      refine (hDg _).trans ?_
      rw [show Ps + Ps * Y - (Ps + Ps * Y') = Ps * (Y - Y') by noncomm_ring]
      exact hPsY
    have hYZ : ‖Y * Z - Y' * Z'‖ ≤ μ * ‖Y - Y'‖ := by
      rw [show Y * Z - Y' * Z' = (Y - Y') * Z + Y' * (Z - Z') by noncomm_ring]
      refine (op_add_le _ _).trans (max_le ?_ ?_)
      · calc ‖(Y - Y') * Z‖ ≤ ‖Y - Y'‖ * μ := opNorm_mul_le_mul_of_le _ _ le_rfl hZ
          _ = μ * ‖Y - Y'‖ := mul_comm _ _
      · calc ‖Y' * (Z - Z')‖ ≤ 1 * (μ * ‖Y - Y'‖) :=
              opNorm_mul_le_mul_of_le _ _ (hY'.trans hκ1.le) hZZ
          _ = μ * ‖Y - Y'‖ := one_mul _
    have hB : ‖(Ps + Ps * Y - Y * Z) - (Ps + Ps * Y' - Y' * Z')‖ ≤ μ * ‖Y - Y'‖ := by
      rw [show (Ps + Ps * Y - Y * Z) - (Ps + Ps * Y' - Y' * Z') =
          Ps * (Y - Y') - (Y * Z - Y' * Z') by noncomm_ring]
      exact (op_sub_le _ _).trans (max_le hPsY hYZ)
    rw [hdiff, norm_neg]
    calc ‖weightedBlockSum K V (adjointInverseBlockCoeff γ μ) ((Ps + Ps * Y - Y * Z) - (Ps + Ps * Y' - Y' * Z'))‖
        ≤ κ * ‖(Ps + Ps * Y - Y * Z) - (Ps + Ps * Y' - Y' * Z')‖ := weightedBlockSum_norm _ _ hκ0 hκ
      _ ≤ κ * (μ * ‖Y - Y'‖) := mul_le_mul_of_nonneg_left hB hκ0
      _ = q * ‖Y - Y'‖ := by rw [hq]; ring
  have hcontr : ContractingWith q.toNNReal (hmaps.restrict (blockDiagonalizingMap γ μ Ps) _ _) := by
    refine ⟨Real.toNNReal_lt_one.2 hκ1, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Real.coe_toNNReal _ hq0, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have hx := x.2; have hy := y.2
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    exact hlip _ _ hx hy
  obtain ⟨Y, hYs, hfix, -⟩ := hcontr.exists_fixedPoint' (Metric.isClosed_closedBall.isComplete)
    hmaps (Metric.mem_closedBall_self hq0) (edist_ne_top _ _)
  rw [Metric.mem_closedBall, dist_zero_right] at hYs
  exact ⟨Y, hYs, hfix⟩

end fp

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem
