import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.SeriesFamilies.KoszulComplexes

namespace AbsoluteGrothendieck.InnerNilpotentPart.SeriesFamilies
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.K Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {p}
def mulOneSubSq {K : Type} [CommRing K] {h : ℕ} (R : Matrix (Fin h) (Fin h) K) : Matrix (Fin h) (Fin h) K :=
  R * (1 - R) ^ 2

theorem isLevelTorsionPoint_succ {h k : ℕ} {z : Fin h → ℂ_[p]} (hz : isLevelTorsionPoint p k z) : isLevelTorsionPoint p (k + 1) z := fun m => by
  rw [pow_succ, pow_mul, hz m, one_pow]

theorem familyOrder_matrix_mul (hN : GaussNormAlgebraBounds p) {h n m : ℕ} {M N : Matrix (Fin h) (Fin h) (tateSeriesFamily p h)}
    (hM : ∀ i j, seriesFamilyHasOrder n (M i j)) (hN' : ∀ i j, seriesFamilyHasOrder m (N i j)) (i j : Fin h) : seriesFamilyHasOrder (n + m) ((M * N) i j) := by
  rw [Matrix.mul_apply]
  exact familyOrder_sum hN _ fun l => familyOrder_mul hN (hM i l) (hN' l j)

theorem familyOrder_matrix_one (hN : GaussNormAlgebraBounds p) {h : ℕ} (i j : Fin h) :
    seriesFamilyHasOrder 0 ((1 : Matrix (Fin h) (Fin h) (tateSeriesFamily p h)) i j) := by
  rw [Matrix.one_apply]
  split_ifs
  · exact familyOrder_one hN
  · exact familyOrder_zero hN

theorem cauchy_exists_tendsto_sum_groupRing_coeff (hQ : AdjacentLevelsCloseAtOne p) {h : ℕ} (hh : 4 ≤ h) {β : levelCoeffFamily p h} (hβ : coeffFamilyHasOrder 3 β)
    (hv : ∀ k z, isLevelTorsionPoint p k z → z ≠ 0 →
      (groupRingEvalAtRoots p (β k) fun m => 1 + z m) = groupRingEvalAtRoots p (β (k + 1)) fun m => 1 + z m) :
    ∃ φ : ℂ_[p], Filter.Tendsto (fun k => ∑ a, β k a) Filter.atTop (nhds φ) := by
  obtain ⟨B, hB, hβ⟩ := hβ
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (p : ℝ)⁻¹ (B * (p : ℝ) ^ 3)
    (inv_lt_one_of_one_lt₀ hp) fun k => ?_)
  rw [dist_eq_norm]
  refine (hQ h k (β k) (β (k + 1)) (B * (p : ℝ) ^ (3 * (k + 1))) (fun a => (hβ k a).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp.le (by omega)) hB)) (hβ (k + 1))
    (rootsOfUnity_of_forall_isLevelTorsionPoint (fun ζ => ζ ≠ 1 → groupRingEvalAtRoots p (β k) ζ = groupRingEvalAtRoots p (β (k + 1)) ζ) fun z hz h1 => hv k z hz ?_)).trans ?_
  · rintro rfl
    exact h1 (by funext m; simp)
  · have h1 : ((p : ℝ)⁻¹) ^ (h * k) ≤ ((p : ℝ)⁻¹) ^ (4 * k) :=
      pow_le_pow_of_le_one (by positivity) (inv_lt_one_of_one_lt₀ hp).le (Nat.mul_le_mul_right k hh)
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
    have : (p : ℝ) ≠ 0 := by positivity
    simp only [mul_add, pow_add, mul_comm _ k, pow_mul, inv_pow, mul_one]
    field_simp

theorem exists_thirdOrderCoefficients (hD : PowerSeriesDivisionStep p) (hN : GaussNormAlgebraBounds p) (hH : ProportionalGridVectorIsMultiple p) (hQ : AdjacentLevelsCloseAtOne p) {h : ℕ} (hh : 4 ≤ h)
    {rh : Fin h → tateSeriesFamily p h} {s : Fin h → ℂ_[p]} {q : (k : ℕ) → Fin h → Fin h → ZMod (p ^ k)}
    {π : Equiv.Perm (Fin h)} (hr : hasStandardGridForm rh s q π) {A : Matrix (Fin h) (Fin h) (tateSeriesFamily p h)}
    (hA : ∀ i j, seriesFamilyHasOrder 1 (A i j))
    (hc : ∀ k z (hz : isLevelTorsionPoint p k z), A.map (seriesFamilyEval hz) = A.map (seriesFamilyEval (isLevelTorsionPoint_succ hz)) ∧
      ∀ i, seriesFamilyEval hz (rh i) = seriesFamilyEval (isLevelTorsionPoint_succ hz) (rh i))
    (hv : ∀ k z (hz : isLevelTorsionPoint p k z) j, ∃ b : ℂ_[p], ∀ i,
      mulOneSubSq (A.map (seriesFamilyEval hz)) i j = b * seriesFamilyEval hz (rh i)) :
    ∃ (β : Fin h → levelCoeffFamily p h) (φ : Fin h → ℂ_[p]), (∀ j, coeffFamilyHasOrder 3 (β j)) ∧
      (∀ k z (hz : isLevelTorsionPoint p k z) i j, mulOneSubSq (A.map (seriesFamilyEval hz)) i j =
        (groupRingEvalAtRoots p (β j k) fun m => 1 + z m) * seriesFamilyEval hz (rh i)) ∧
      ∀ j, Filter.Tendsto (fun k => ∑ a, β j k a) Filter.atTop (nhds (φ j)) := by
  have h1 : ∀ i j, seriesFamilyHasOrder 1 ((1 - A) i j) := fun i j =>
    (familyOrder_add_sub hN (familyOrder_mono (familyOrder_matrix_one hN i j) zero_le_one) (hA i j)).2
  have h3 : ∀ i j, seriesFamilyHasOrder 3 (mulOneSubSq A i j) := by
    unfold mulOneSubSq; rw [pow_two]; exact familyOrder_matrix_mul hN hA (familyOrder_matrix_mul hN h1 h1)
  have he : ∀ k z (hz : isLevelTorsionPoint p k z) i j, seriesFamilyEval hz (mulOneSubSq A i j) =
      mulOneSubSq (A.map (seriesFamilyEval hz)) i j := fun k z hz i j => by
    have : (seriesFamilyEval hz).mapMatrix (mulOneSubSq A) = mulOneSubSq (A.map (seriesFamilyEval hz)) := by
      unfold mulOneSubSq
      rw [map_mul, map_pow, map_sub, map_one]; rfl
    rw [← this]; rfl
  choose β hβ hb using fun j => exists_groupRing_family_eval_eq_mul hD hH hr (by omega) (b := fun i => mulOneSubSq A i j) (fun i => h3 i j)
    fun k z hz => by simpa only [he] using hv k z hz j
  simp only [he] at hb
  choose φ hφ using fun j => cauchy_exists_tendsto_sum_groupRing_coeff hQ hh (hβ j) fun k z hz h0 => by
    obtain ⟨i, hi⟩ := exists_eval_ne_zero_of_torsionPoint_ne_zero hr hz h0
    refine mul_right_cancel₀ hi ?_
    rw [← hb j k z hz i, (hc k z hz).1, (hc k z hz).2, hb j _ z (isLevelTorsionPoint_succ hz) i]
  exact ⟨β, φ, hβ, fun k z hz i j => hb j k z hz i, hφ⟩

end
end AbsoluteGrothendieck.InnerNilpotentPart.SeriesFamilies
