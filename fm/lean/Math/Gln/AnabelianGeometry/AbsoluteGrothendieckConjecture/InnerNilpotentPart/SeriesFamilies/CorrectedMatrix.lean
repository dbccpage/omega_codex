import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.SeriesFamilies.ThirdOrderCoefficients

namespace AbsoluteGrothendieck.InnerNilpotentPart.SeriesFamilies
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.K Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {p}
theorem rank_sub_vecMulVec_le_rank_sq {K : Type} [Field K] {h : ℕ} (R : Matrix (Fin h) (Fin h) K) (r b : Fin h → K)
    (hb : ∀ i j, mulOneSubSq R i j = b j * r i) :
    (R - vecMulVec r b).rank ≤ (R ^ 2).rank ∧ (R *ᵥ r = 0 → ∑ j, b j * r j = 0) := by
  have e : vecMulVec r b = R * (1 - R) ^ 2 := by
    ext i j; rw [vecMulVec_apply, mul_comm, ← hb]; rfl
  refine ⟨?_, fun h0 => ?_⟩
  · rw [e, show R - R * (1 - R) ^ 2 = R ^ 2 * (1 + 1 - R) by noncomm_ring]
    exact rank_mul_le_left _ _
  · have h1 : vecMulVec r b *ᵥ r = 0 := by
      rw [e, show R * (1 - R) ^ 2 = (1 - R) ^ 2 * R by noncomm_ring, ← mulVec_mulVec, h0, mulVec_zero]
    have h2 : ∀ i, r i * ∑ j, b j * r j = 0 := fun i => by
      have := congrFun h1 i
      simpa [Matrix.mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_assoc] using this
    refine pow_eq_zero_iff (two_ne_zero) |>.1 ?_
    rw [pow_two, Finset.sum_mul]
    exact Finset.sum_eq_zero fun i _ => by rw [mul_assoc, h2, mul_zero]

theorem correctedMatrix_jets_of_rank_sq_le (hD : PowerSeriesDivisionStep p) (hG : LogarithmProperties p) (hL : LiftExists p) (hN : GaussNormAlgebraBounds p) (hU : AugmentationIdealGenerators p) {h g : ℕ}
    {rh : Fin h → tateSeriesFamily p h} {s : Fin h → ℂ_[p]} {q : (k : ℕ) → Fin h → Fin h → ZMod (p ^ k)}
    {π : Equiv.Perm (Fin h)} (hr : hasStandardGridForm rh s q π) (hr0 : ∀ i, seriesFamilyHasOrder 0 (rh i))
    {A : Matrix (Fin h) (Fin h) (tateSeriesFamily p h)} (hA : ∀ i j, seriesFamilyHasOrder 1 (A i j)) {y : Fin h → ℂ_[p]} (hy : y ≠ 0)
    {β : Fin h → levelCoeffFamily p h} {φ x : Fin h → ℂ_[p]} (hβ : ∀ j, coeffFamilyHasOrder 3 (β j))
    (hb : ∀ k z (hz : isLevelTorsionPoint p k z) i j, mulOneSubSq (A.map (seriesFamilyEval hz)) i j =
      (groupRingEvalAtRoots p (β j k) fun m => 1 + z m) * seriesFamilyEval hz (rh i))
    (hφ : ∀ j, Filter.Tendsto (fun k => ∑ a, β j k a) Filter.atTop (nhds (φ j)))
    (hx : ∀ k j, seriesFamilyDeriv (isLevelTorsionPoint_zero h k) y (rh j) = x j)
    (hg : ∀ k z (hz : isLevelTorsionPoint p k z), (A.map (seriesFamilyEval hz) ^ 2).rank ≤ g)
    (hv : ∀ k z (hz : isLevelTorsionPoint p k z) i, seriesFamilyEval hz ((A *ᵥ rh) i) = 0 ∧ seriesFamilyDeriv hz y ((A *ᵥ rh) i) = 0) :
    ∃ M : Matrix (Fin h) (Fin h) (tateSeriesFamily p h), (∀ I J, seriesFamilyHasOrder (g + 2 + 3) (sortedMinor (g + 3) M I J)) ∧
      (∀ k z (hz : isLevelTorsionPoint p k z), (M.map (seriesFamilyEval hz)).rank ≤ g) ∧
      (∀ k z (hz : isLevelTorsionPoint p k z) i, seriesFamilyEval hz ((M *ᵥ rh) i) = 0 ∧ seriesFamilyDeriv hz y ((M *ᵥ rh) i) = 0) ∧
      ∀ k, M.map (seriesFamilyEval (isLevelTorsionPoint_zero h k)) = A.map (seriesFamilyEval (isLevelTorsionPoint_zero h k)) ∧ ∀ i j, seriesFamilyDeriv (isLevelTorsionPoint_zero h k) y (M i j) =
        seriesFamilyDeriv (isLevelTorsionPoint_zero h k) y (A i j) + (∑ l, (∑ a, β l k a) * x l) * (1 : Matrix (Fin h) (Fin h) ℂ_[p]) i j -
          x i * ∑ a, β j k a := by
  choose f hf hfe using fun j => exists_seriesFamily_lift_coeffFamily hL (hβ j)
  replace hb : ∀ k z (hz : isLevelTorsionPoint p k z) i j, mulOneSubSq (A.map (seriesFamilyEval hz)) i j = seriesFamilyEval hz (f j) * seriesFamilyEval hz (rh i) :=
    fun k z hz i j => by rw [hfe]; exact hb k z hz i j
  have hf0 : ∀ k j, seriesFamilyEval (isLevelTorsionPoint_zero h k) (f j) = ∑ a, β j k a := fun k j => by rw [hfe, groupRingEvalAtRoots_one_add_zero]
  obtain ⟨F, hF⟩ : ∃ F, F = ∑ l, f l * rh l := ⟨_, rfl⟩
  have hFO : seriesFamilyHasOrder 3 F := hF ▸ familyOrder_sum hN _ fun l => familyOrder_mul hN (n := 3) (m := 0) (hf l) (hr0 l)
  have halg := fun k z (hz : isLevelTorsionPoint p k z) =>
    rank_sub_vecMulVec_le_rank_sq _ (fun i => seriesFamilyEval hz (rh i)) (fun j => seriesFamilyEval hz (f j)) (hb k z hz)
  have hFE : ∀ k z (hz : isLevelTorsionPoint p k z), seriesFamilyEval hz F = 0 := fun k z hz => by
    rw [hF, map_sum]
    simp only [map_mul]
    refine (halg k z hz).2 (funext fun i => ?_)
    simpa [Matrix.mulVec, dotProduct, map_sum] using (hv k z hz i).1
  obtain ⟨μ, hμ, hμe⟩ := exists_coeffFamily_eq_seriesFamilyJet hD (n := 2) 1 y hFO fun k y' z m hz hm => by
    obtain rfl : m = 0 := by omega
    exact hFE k z hz
  have hμD : ∀ k z (hz : isLevelTorsionPoint p k z), seriesFamilyDeriv hz y F = groupRingEvalAtRoots p (μ k) fun m => 1 + z m := hμe
  have hm0 : ∀ k, ∑ a, μ k a = ∑ l, (∑ a, β l k a) * x l := fun k => by
    rw [← groupRingEvalAtRoots_one_add_zero, ← hμD k 0 (isLevelTorsionPoint_zero h k), hF, map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [seriesFamilyDeriv_mul, hf0, hx, seriesFamilyEval_zero_of_hasStandardGridForm hr, mul_zero, add_zero]
  obtain ⟨B, hB⟩ := (tendsto_finsetSum Finset.univ fun l _ => (hφ l).mul_const (x l)).norm.bddAbove_range
  obtain ⟨c, hc, hce⟩ := exists_const_seriesFamily hN h (fun k => ∑ l, (∑ a, β l k a) * x l) B fun k => hB ⟨k, rfl⟩
  obtain ⟨γ, hγ, hγe⟩ := exists_sub_augmentation_eq_sum_seriesFamilyEval hL hU hr hμ
  obtain ⟨w, hw, hwe⟩ := exists_log_seriesFamily hN hG hy
  have hone : ∀ k z (hz : isLevelTorsionPoint p k z) i j,
      seriesFamilyEval hz ((1 : Matrix (Fin h) (Fin h) (tateSeriesFamily p h)) i j) = (1 : Matrix (Fin h) (Fin h) ℂ_[p]) i j := by
    intro k z hz i j
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  refine ⟨(A + (w * c) • 1) + vecMulVec rh fun l => w * γ l - f l, seriesFamilyHasOrder_sortedMinor hN (fun i j =>
    (familyOrder_add_sub hN (hA i j) (familyOrder_mul hN (familyOrder_mul hN hw hc) (familyOrder_matrix_one hN i j))).1) hr0
    fun l => (familyOrder_add_sub hN (familyOrder_mul hN hw (hγ l)) (hf l)).2, fun k z hz => ?_, fun k z hz i => ?_, fun k => ⟨?_, fun i j => ?_⟩⟩
  · refine le_trans (le_of_eq (congrArg _ ?_)) ((halg k z hz).1.trans (hg k z hz))
    ext i j
    simp [vecMulVec_apply, (hwe k z hz).1, sub_eq_add_neg]
  · have e : (((A + (w * c) • 1) + vecMulVec rh fun l => w * γ l - f l) *ᵥ rh) i =
        (A *ᵥ rh) i + w * (c * rh i) + rh i * (w * (∑ l, γ l * rh l) - F) := by
      rw [add_mulVec, add_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec, hF]
      simp [dotProduct, Finset.mul_sum, mul_comm, mul_sub, mul_left_comm]
    have e2 : seriesFamilyEval hz (∑ l, γ l * rh l) = seriesFamilyDeriv hz y F - seriesFamilyEval hz c := by
      rw [hμD, (hce k z hz).1, ← hm0, hγe k z hz, map_sum]
      simp only [map_mul]
    rw [e]
    simp only [map_add, map_sub, map_mul, seriesFamilyDeriv_mul, e2, hv k z hz i, hwe k z hz, hFE k z hz]
    exact ⟨by ring, by ring⟩
  · ext i j
    simp [vecMulVec_apply, (hwe k 0 (isLevelTorsionPoint_zero h k)).1, seriesFamilyEval_zero_of_hasStandardGridForm hr]
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, map_add, map_sub, map_mul,
      seriesFamilyDeriv_mul, hwe k 0 (isLevelTorsionPoint_zero h k), seriesFamilyEval_zero_of_hasStandardGridForm hr, hx, hf0, hce k 0 (isLevelTorsionPoint_zero h k), hone]
    ring

end
end AbsoluteGrothendieck.InnerNilpotentPart.SeriesFamilies
