import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.SeriesFamilies.KoszulComplexes

namespace AbsoluteGrothendieck.InnerNilpotentPart.SeriesFamilies
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.K Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {p}
theorem exists_taylorHom_seriesFamily (hT : TaylorSeriesAtTorsionPoint p) {h k : ℕ} {z : Fin h → ℂ_[p]} (hz : isLevelTorsionPoint p k z) (y : Fin h → ℂ_[p]) :
    ∃ τ : tateSeriesFamily p h →+* PowerSeries ℂ_[p], (∀ F n, seriesFamilyJet k z y n F = (n.factorial : ℂ_[p]) * PowerSeries.coeff n (τ F)) ∧
      (∀ F, PowerSeries.coeff 0 (τ F) = seriesFamilyEval hz F) ∧ ∀ F, PowerSeries.coeff 1 (τ F) = seriesFamilyDeriv hz y F := by
  obtain ⟨τ, hτ⟩ := hT h k z y hz
  refine ⟨τ.comp (Pi.evalRingHom _ k), fun F n => ?_, fun F => ?_, fun F => ?_⟩
  · have : (n.factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    have e := hτ (F k) n
    rw [eq_div_iff this, mul_comm] at e
    exact e.symm
  · exact (hτ (F k) 0).trans (by simp [seriesFamilyEval_apply])
  · exact (hτ (F k) 1).trans (by simp [seriesFamilyDeriv_apply])

theorem koszul_sum_seriesFamilyJet_sortedMinor_eq_zero (hT : TaylorSeriesAtTorsionPoint p) (hM : MinimalOrMinorStatement) {h k g : ℕ} {z : Fin h → ℂ_[p]} (hz : isLevelTorsionPoint p k z)
    (y : Fin h → ℂ_[p]) (M : Matrix (Fin h) (Fin h) (tateSeriesFamily p h)) (hg : (M.map (seriesFamilyEval hz)).rank ≤ g) :
    (∀ (I J : Finset (Fin h)) (m : ℕ), m < 3 → seriesFamilyJet k z y m (sortedMinor (g + 3) M I J) = 0) ∧
    (∀ I J : Finset (Fin h), seriesFamilyJet k z y 3 (sortedMinor (g + 3) M I J) =
      6 * PowerSeries.coeff 3 (sortedMinor (g + 3) (lin (M.map (seriesFamilyEval hz)) (M.map (seriesFamilyDeriv hz y))) I J)) ∧
    ∀ r : Fin h → tateSeriesFamily p h, (∀ i, seriesFamilyEval hz ((M *ᵥ r) i) = 0 ∧ seriesFamilyDeriv hz y ((M *ᵥ r) i) = 0) →
      ∀ I J' : Finset (Fin h), I.card = g + 3 → J'.card = g + 2 →
        ∑ j ∈ J'ᶜ, insertionSign J' j * seriesFamilyEval hz (r j) * seriesFamilyJet k z y 3 (sortedMinor (g + 3) M I (insert j J')) = 0 := by
  obtain ⟨τ, hJ, h0, h1⟩ := exists_taylorHom_seriesFamily hT hz y
  have c0 : cf 0 (M.map τ) = M.map (seriesFamilyEval hz) := by ext i j; exact h0 _
  have c1 : cf 1 (M.map τ) = M.map (seriesFamilyDeriv hz y) := by ext i j; exact h1 _
  obtain ⟨ha, hb, hc⟩ := hM ℂ_[p] h g (M.map τ) (c0 ▸ hg)
  have h6 : ((Nat.factorial 3 : ℕ) : ℂ_[p]) = 6 := by norm_num [Nat.factorial]
  refine ⟨fun I J m hm => ?_, fun I J => ?_, fun r hr I J' hI hJ' => ?_⟩
  · rw [hJ, map_sortedMinor, ha I J m hm, mul_zero]
  · rw [hJ, map_sortedMinor, hb, c0, c1, h6]
  · have key := hc (fun j => τ (r j)) (fun i m hm => by
      have e : (M.map τ *ᵥ fun j => τ (r j)) i = τ ((M *ᵥ r) i) := by
        simp [Matrix.mulVec, dotProduct, map_sum]
      rw [e]
      interval_cases m
      · rw [h0, (hr i).1]
      · rw [h1, (hr i).2]) I J' hI hJ'
    rw [← mul_zero (6 : ℂ_[p]), ← key, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hJ, map_sortedMinor, h0, h6]; ring

theorem tendsto_leadingForm_sortedMinor_zero (hT : TaylorSeriesAtTorsionPoint p) (hD : PowerSeriesDivisionStep p) (hM : MinimalOrMinorStatement) {h g : ℕ} {rh : Fin h → tateSeriesFamily p h}
    {s : Fin h → ℂ_[p]} {q : (k : ℕ) → Fin h → Fin h → ZMod (p ^ k)} {π : Equiv.Perm (Fin h)}
    (hr : hasStandardGridForm rh s q π) (y : Fin h → ℂ_[p]) (M : Matrix (Fin h) (Fin h) (tateSeriesFamily p h))
    (hO : ∀ I J, seriesFamilyHasOrder (g + 2 + 3) (sortedMinor (g + 3) M I J))
    (hg : ∀ k z (hz : isLevelTorsionPoint p k z), (M.map (seriesFamilyEval hz)).rank ≤ g)
    (hv : ∀ k z (hz : isLevelTorsionPoint p k z) i, seriesFamilyEval hz ((M *ᵥ rh) i) = 0 ∧ seriesFamilyDeriv hz y ((M *ᵥ rh) i) = 0)
    (I J : Finset (Fin h)) (hI : I.card = g + 3) (hJ : J.card = g + 3) :
    Filter.Tendsto (fun k => PowerSeries.coeff 3 (sortedMinor (g + 3)
      (lin (M.map (seriesFamilyEval (isLevelTorsionPoint_zero h k))) (M.map (seriesFamilyDeriv (isLevelTorsionPoint_zero h k) y))) I J)) Filter.atTop (nhds 0) := by
  choose c hc he using fun J => exists_coeffFamily_eq_seriesFamilyJet hD 3 y (hO I J)
    fun k y' z m hz hm => (koszul_sum_seriesFamilyJet_sortedMinor_eq_zero hT hM hz y' M (hg k z hz)).1 I J m hm
  have key := tendsto_augmentation_koszul_zero hr hc (fun J' hJ' k z hz => by
    rw [← (koszul_sum_seriesFamilyJet_sortedMinor_eq_zero hT hM hz y M (hg k z hz)).2.2 rh (hv k z hz) I J' hI hJ']
    exact Finset.sum_congr rfl fun j _ => by rw [he _ k z hz]) J hJ
  have k2 := key.const_mul (6 : ℂ_[p])⁻¹
  rw [mul_zero] at k2
  refine k2.congr fun k => ?_
  rw [← groupRingEvalAtRoots_one_add_zero, ← he J k 0 (isLevelTorsionPoint_zero h k), (koszul_sum_seriesFamilyJet_sortedMinor_eq_zero hT hM (isLevelTorsionPoint_zero h k) y M (hg k _ _)).2.1, ← mul_assoc,
    inv_mul_cancel₀ (by norm_num), one_mul]

end
end AbsoluteGrothendieck.InnerNilpotentPart.SeriesFamilies
