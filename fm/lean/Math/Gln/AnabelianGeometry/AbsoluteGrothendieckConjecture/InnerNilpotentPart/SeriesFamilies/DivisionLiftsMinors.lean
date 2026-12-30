import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.SeriesFamilies.Defs

namespace AbsoluteGrothendieck.InnerNilpotentPart.SeriesFamilies
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.K Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {p}
theorem inv_pow_mul_pow_add_mul (n j k : ℕ) : ((p : ℝ)⁻¹) ^ (j * k) * (p : ℝ) ^ ((n + j) * k) = (p : ℝ) ^ (n * k) := by
  have : (p : ℝ) ≠ 0 := (zero_lt_one.trans_le (one_le_prime_real (p := p))).ne'
  rw [add_mul, pow_add, inv_pow]; field_simp

theorem exists_coeffFamily_eq_seriesFamilyJet (hD : PowerSeriesDivisionStep p) {h n : ℕ} (j : ℕ) (y : Fin h → ℂ_[p]) {F : tateSeriesFamily p h} (H : seriesFamilyHasOrder (n + j) F)
    (hv : ∀ (k : ℕ) (y' z : Fin h → ℂ_[p]) (m : ℕ), isLevelTorsionPoint p k z → m < j → seriesFamilyJet k z y' m F = 0) :
    ∃ c : levelCoeffFamily p h, coeffFamilyHasOrder n c ∧ ∀ k z, isLevelTorsionPoint p k z → seriesFamilyJet k z y j F = groupRingEvalAtRoots p (c k) fun m => 1 + z m := by
  obtain ⟨C, h0, hC⟩ := hD h j y
  obtain ⟨B, hB, H⟩ := H
  choose c hc hv using fun k => hC k _ _ (H k) (hv k)
  refine ⟨c, ⟨C * B, mul_nonneg h0 hB, fun k a => (hc k a).trans (le_of_eq ?_)⟩, hv⟩
  rw [← inv_pow_mul_pow_add_mul n j k]; ring

theorem exists_seriesFamily_lift_coeffFamily (hL : LiftExists p) {h n : ℕ} {c : levelCoeffFamily p h} (H : coeffFamilyHasOrder n c) :
    ∃ F : tateSeriesFamily p h, seriesFamilyHasOrder n F ∧ ∀ k z (hz : isLevelTorsionPoint p k z), seriesFamilyEval hz F = groupRingEvalAtRoots p (c k) fun m => 1 + z m := by
  obtain ⟨B, hB, H⟩ := H
  choose f hf hv using fun k => hL h k (c k) _ (H k)
  exact ⟨fun k => ⟨f k, (hf k).1⟩, ⟨B, hB, hf⟩, hv⟩

theorem directionalDerivation_C {h : ℕ} (y : Fin h → ℂ_[p]) (a : ℂ_[p]) :
    directionalDerivation p y (MvPowerSeries.C a : MvPowerSeries (Fin h) ℂ_[p]) = 0 := by
  unfold directionalDerivation invariantDerivationPadicComplex
  refine Finset.sum_eq_zero fun i _ => ?_
  have : (MvPowerSeries.C a : MvPowerSeries (Fin h) ℂ_[p]) = a • 1 := by
    rw [MvPowerSeries.smul_eq_C_mul, mul_one]
  rw [this, Derivation.map_smul, Derivation.map_one_eq_zero, smul_zero, mul_zero, smul_zero]

theorem exists_const_seriesFamily (hN : GaussNormAlgebraBounds p) (h : ℕ) (a : ℕ → ℂ_[p]) (B : ℝ) (H : ∀ k, ‖a k‖ ≤ B) :
    ∃ F : tateSeriesFamily p h, seriesFamilyHasOrder 0 F ∧ ∀ k z (hz : isLevelTorsionPoint p k z), seriesFamilyEval hz F = a k ∧ ∀ y, seriesFamilyDeriv hz y F = 0 := by
  refine ⟨fun k => ⟨_, ((hN h k).2.2.1 (a k)).1⟩, ⟨B, (norm_nonneg _).trans (H 0), fun k =>
    nm_mono_bound ((hN h k).2.2.1 (a k)) (by simpa using H k)⟩, fun k z hz => ⟨evalCpPowerSeries_C p z _, fun y => ?_⟩⟩
  rw [seriesFamilyDeriv_apply, directionalDerivation_C, evalCpPowerSeries_zero]

theorem exists_log_seriesFamily (hN : GaussNormAlgebraBounds p) (hL : LogarithmProperties p) {h : ℕ} {y : Fin h → ℂ_[p]} (hy : y ≠ 0) :
    ∃ w : tateSeriesFamily p h, seriesFamilyHasOrder 1 w ∧ ∀ k z (hz : isLevelTorsionPoint p k z), seriesFamilyEval hz w = 0 ∧ seriesFamilyDeriv hz y w = 1 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  obtain ⟨C, h0, hC⟩ := hL
  obtain ⟨F, hF, hv⟩ := exists_const_seriesFamily hN h (fun _ => (y j)⁻¹) _ fun _ => le_rfl
  obtain ⟨L, hL⟩ : ∃ L : tateSeriesFamily p h, L = fun k => ⟨_, (hC h k j).1.1⟩ := ⟨_, rfl⟩
  have hO : seriesFamilyHasOrder 1 L := ⟨C, h0, fun k => by rw [hL, one_mul]; exact (hC h k j).1⟩
  refine ⟨F * L, familyOrder_mul hN hF hO, fun k z hz => ?_⟩
  have e1 : seriesFamilyEval hz L = 0 := by rw [hL]; exact (hC h k j).2.1 z hz
  have e2 : seriesFamilyDeriv hz y L = y j := by
    rw [hL, seriesFamilyDeriv_apply, (hC h k j).2.2 y]; exact evalCpPowerSeries_C p z _
  rw [map_mul, seriesFamilyDeriv_mul, e1, e2, (hv k z hz).1]
  exact ⟨mul_zero _, by rw [mul_zero, add_zero]; exact inv_mul_cancel₀ hj⟩

def seriesFamilyComponent {h : ℕ} (k : ℕ) : tateSeriesFamily p h →+* MvPowerSeries (Fin h) ℂ_[p] :=
  (tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k)).subtype.comp (Pi.evalRingHom _ k)

theorem seriesFamilyHasOrder_sortedMinor (hN : GaussNormAlgebraBounds p) {h m : ℕ} {M : Matrix (Fin h) (Fin h) (tateSeriesFamily p h)} {u v : Fin h → tateSeriesFamily p h}
    (hM : ∀ i j, seriesFamilyHasOrder 1 (M i j)) (hu : ∀ i, seriesFamilyHasOrder 0 (u i)) (hv : ∀ i, seriesFamilyHasOrder 3 (v i)) (I J : Finset (Fin h)) :
    seriesFamilyHasOrder (m + 3) (sortedMinor (m + 1) (M + vecMulVec u v) I J) := by
  obtain ⟨a, ha, hM⟩ := familyOrder_uniform_bound (F := fun x : Fin h × Fin h => M x.1 x.2) fun x => hM x.1 x.2
  obtain ⟨b, hb, hu⟩ := familyOrder_uniform_bound hu
  obtain ⟨c, hc, hv⟩ := familyOrder_uniform_bound hv
  refine ⟨a ^ (m + 1) + a ^ m * (b * c), by positivity, fun k => ?_⟩
  have key := (hN h k).2.2.2 h m (M.map (seriesFamilyComponent k)) (fun i => seriesFamilyComponent k (u i)) (fun i => seriesFamilyComponent k (v i)) _ _ _
    (fun i j => hM (i, j) k) (fun i => hu i k) (fun i => hv i k) (by positivity) (by positivity) (by positivity) I J
  have e : (M + vecMulVec u v).map (seriesFamilyComponent k) =
      M.map (seriesFamilyComponent k) + vecMulVec (fun i => seriesFamilyComponent k (u i)) (fun i => seriesFamilyComponent k (v i)) := by
    ext1 i j
    simp [vecMulVec_apply]
  rw [← e, ← map_sortedMinor] at key
  refine nm_mono_bound key ?_
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (p : ℝ) ^ k := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := hx ▸ one_le_pow₀ one_le_prime_real
  simp only [mul_comm _ k, pow_mul, ← hx]
  have h1 : x ^ (m + 1) ≤ x ^ (m + 3) := pow_le_pow_right₀ hx1 (by omega)
  have h2 : 0 ≤ a ^ m * (b * c) * x ^ (m + 3) := by positivity
  have h3 : 0 ≤ a ^ (m + 1) * x ^ (m + 3) := by positivity
  have h4 : a ^ (m + 1) * x ^ (m + 1) ≤ a ^ (m + 1) * x ^ (m + 3) := by gcongr
  refine max_le ?_ ?_
  · calc (a * x ^ 1) ^ (m + 1) = a ^ (m + 1) * x ^ (m + 1) := by ring
      _ ≤ _ := by rw [add_mul]; linarith
  · calc (a * x ^ 1) ^ m * (b * x ^ 0 * (c * x ^ 3)) = a ^ m * (b * c) * x ^ (m + 3) := by ring
      _ ≤ _ := by rw [add_mul]; linarith

end
end AbsoluteGrothendieck.InnerNilpotentPart.SeriesFamilies
