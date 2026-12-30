import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.AnalyticStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.MinorBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.EvaluationOfMinors

namespace AbsoluteGrothendieck.InnerNilpotentPart.SeriesFamilies
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.K Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

abbrev tateSeriesFamily (h : ℕ) : Type := ∀ k : ℕ, tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k)
abbrev levelCoeffFamily (h : ℕ) : Type := ∀ k : ℕ, (Fin h → ZMod (p ^ k)) → ℂ_[p]

variable {p}
def seriesFamilyHasOrder {h : ℕ} (n : ℕ) (F : tateSeriesFamily p h) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, HasTateGaussNormLe p k (F k : MvPowerSeries (Fin h) ℂ_[p]) (C * (p : ℝ) ^ (n * k))
def coeffFamilyHasOrder {h : ℕ} (n : ℕ) (c : levelCoeffFamily p h) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (a : Fin h → ZMod (p ^ k)), ‖c k a‖ ≤ C * (p : ℝ) ^ (n * k)
def seriesFamilyJet {h : ℕ} (k : ℕ) (z y : Fin h → ℂ_[p]) (n : ℕ) (F : tateSeriesFamily p h) : ℂ_[p] :=
  evalCpPowerSeries p z ((directionalDerivation p y)^[n] (F k : MvPowerSeries (Fin h) ℂ_[p]))

theorem norm_le_radius_of_isLevelTorsionPoint {h k : ℕ} {z : Fin h → ℂ_[p]} (hz : isLevelTorsionPoint p k z) (m : Fin h) : ‖z m‖ ≤ torsionPointRadius p k :=
  torsion_norm_le_levelRadius_of_one_add_pow_eq_one p k (z m) (hz m)

def seriesFamilyEval {h k : ℕ} {z : Fin h → ℂ_[p]} (hz : isLevelTorsionPoint p k z) : tateSeriesFamily p h →+* ℂ_[p] :=
  (tateAlgebraEvalHom p (norm_le_radius_of_isLevelTorsionPoint hz)).comp (Pi.evalRingHom _ k)

theorem seriesFamilyEval_apply {h k : ℕ} {z : Fin h → ℂ_[p]} (hz : isLevelTorsionPoint p k z) (F : tateSeriesFamily p h) :
    seriesFamilyEval hz F = evalCpPowerSeries p z (F k : MvPowerSeries (Fin h) ℂ_[p]) := rfl

def seriesFamilyDeriv {h k : ℕ} {z : Fin h → ℂ_[p]} (hz : isLevelTorsionPoint p k z) (y : Fin h → ℂ_[p]) : tateSeriesFamily p h →+ ℂ_[p] where
  toFun F := evalCpPowerSeries p z (directionalDerivation p y (F k : MvPowerSeries (Fin h) ℂ_[p]))
  map_zero' := by
    show evalCpPowerSeries p z (directionalDerivation p y 0) = 0
    rw [directionalDerivation_zero, evalCpPowerSeries_zero]
  map_add' F G := by
    show evalCpPowerSeries p z (directionalDerivation p y ((F k : MvPowerSeries (Fin h) ℂ_[p]) + G k)) = _
    have hr := torsionRadius_pos (p := p) k
    rw [directionalDerivation_add, evalCpPowerSeries_add p (norm_le_radius_of_isLevelTorsionPoint hz) (directionalDerivation_mem_tateAlgebra p hr y (F k).2) (directionalDerivation_mem_tateAlgebra p hr y (G k).2)]

theorem seriesFamilyDeriv_apply {h k : ℕ} {z : Fin h → ℂ_[p]} (hz : isLevelTorsionPoint p k z) (y : Fin h → ℂ_[p]) (F : tateSeriesFamily p h) :
    seriesFamilyDeriv hz y F = evalCpPowerSeries p z (directionalDerivation p y (F k : MvPowerSeries (Fin h) ℂ_[p])) := rfl

theorem seriesFamilyDeriv_mul {h k : ℕ} {z : Fin h → ℂ_[p]} (hz : isLevelTorsionPoint p k z) (y : Fin h → ℂ_[p]) (F G : tateSeriesFamily p h) :
    seriesFamilyDeriv hz y (F * G) = seriesFamilyEval hz F * seriesFamilyDeriv hz y G + seriesFamilyDeriv hz y F * seriesFamilyEval hz G := by
  show evalCpPowerSeries p z (directionalDerivation p y ((F k : MvPowerSeries (Fin h) ℂ_[p]) * G k)) = _
  have hr := torsionRadius_pos (p := p) k
  have hF := directionalDerivation_mem_tateAlgebra p hr y (F k).2
  have hG := directionalDerivation_mem_tateAlgebra p hr y (G k).2
  rw [directionalDerivation_mul, evalCpPowerSeries_add p (norm_le_radius_of_isLevelTorsionPoint hz) (Subring.mul_mem _ (F k).2 hG) (Subring.mul_mem _ hF (G k).2),
    evalCpPowerSeries_mul p (norm_le_radius_of_isLevelTorsionPoint hz) (F k).2 hG, evalCpPowerSeries_mul p (norm_le_radius_of_isLevelTorsionPoint hz) hF (G k).2]
  rfl

theorem exists_uniform_nonneg_bound_of_fintype {ι : Type} [Fintype ι] (Q : ι → ℝ → Prop) (hm : ∀ i a b, a ≤ b → Q i a → Q i b)
    (H : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ Q i C) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, Q i C := by
  choose C h0 hQ using H
  exact ⟨∑ i, C i, Finset.sum_nonneg fun i _ => h0 i, fun i =>
    hm i _ _ (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)) (hQ i)⟩

theorem one_le_prime_real : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le

theorem nm_mono_bound {h k : ℕ} {f : MvPowerSeries (Fin h) ℂ_[p]} {a b : ℝ} (H : HasTateGaussNormLe p k f a) (hab : a ≤ b) :
    HasTateGaussNormLe p k f b := ⟨H.1, H.2.trans hab⟩

theorem familyOrder_uniform_bound {h n : ℕ} {ι : Type} [Fintype ι] {F : ι → tateSeriesFamily p h} (H : ∀ i, seriesFamilyHasOrder n (F i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ k : ℕ, HasTateGaussNormLe p k (F i k : MvPowerSeries (Fin h) ℂ_[p]) (C * (p : ℝ) ^ (n * k)) :=
  exists_uniform_nonneg_bound_of_fintype _ (fun _ _ _ hab H k => nm_mono_bound (H k) (by gcongr)) H

theorem coeffFamilyOrder_uniform_bound {h n : ℕ} {ι : Type} [Fintype ι] {c : ι → levelCoeffFamily p h} (H : ∀ i, coeffFamilyHasOrder n (c i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ (k : ℕ) (a : Fin h → ZMod (p ^ k)), ‖c i k a‖ ≤ C * (p : ℝ) ^ (n * k) :=
  exists_uniform_nonneg_bound_of_fintype _ (fun _ _ _ hab H k a => (H k a).trans (by gcongr)) H

theorem familyOrder_mono {h n m : ℕ} {F : tateSeriesFamily p h} (H : seriesFamilyHasOrder n F) (hnm : n ≤ m) : seriesFamilyHasOrder m F := by
  obtain ⟨C, h0, H⟩ := H
  exact ⟨C, h0, fun k => nm_mono_bound (H k)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_prime_real (Nat.mul_le_mul_right k hnm)) h0)⟩

theorem familyOrder_add_sub (hN : GaussNormAlgebraBounds p) {h n : ℕ} {F G : tateSeriesFamily p h} (H : seriesFamilyHasOrder n F) (H' : seriesFamilyHasOrder n G) :
    seriesFamilyHasOrder n (F + G) ∧ seriesFamilyHasOrder n (F - G) := by
  obtain ⟨C, h0, H⟩ := H
  obtain ⟨C', h0', H'⟩ := H'
  have key := fun k => (hN h k).1 _ _ ((C + C') * (p : ℝ) ^ (n * k))
    (nm_mono_bound (H k) (by gcongr; linarith)) (nm_mono_bound (H' k) (by gcongr; linarith))
  exact ⟨⟨C + C', by linarith, fun k => (key k).1⟩, ⟨C + C', by linarith, fun k => (key k).2⟩⟩

theorem familyOrder_mul (hN : GaussNormAlgebraBounds p) {h n m : ℕ} {F G : tateSeriesFamily p h} (H : seriesFamilyHasOrder n F) (H' : seriesFamilyHasOrder m G) :
    seriesFamilyHasOrder (n + m) (F * G) := by
  obtain ⟨C, h0, H⟩ := H
  obtain ⟨C', h0', H'⟩ := H'
  refine ⟨C * C', mul_nonneg h0 h0', fun k => nm_mono_bound ((hN h k).2.1 _ _ _ _ (H k) (H' k)) (le_of_eq ?_)⟩
  rw [add_mul, pow_add]; ring

theorem familyOrder_zero (hN : GaussNormAlgebraBounds p) {h n : ℕ} : seriesFamilyHasOrder n (0 : tateSeriesFamily p h) :=
  ⟨0, le_rfl, fun k => by simpa using (hN h k).2.2.1 0⟩

theorem familyOrder_one (hN : GaussNormAlgebraBounds p) {h : ℕ} : seriesFamilyHasOrder 0 (1 : tateSeriesFamily p h) :=
  ⟨1, zero_le_one, fun k => by simpa using (hN h k).2.2.1 1⟩

theorem familyOrder_sum (hN : GaussNormAlgebraBounds p) {h n : ℕ} {ι : Type} (s : Finset ι) {F : ι → tateSeriesFamily p h}
    (H : ∀ i, seriesFamilyHasOrder n (F i)) : seriesFamilyHasOrder n (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ a b => (familyOrder_add_sub hN a b).1) (familyOrder_zero hN) fun i _ => H i

end
end AbsoluteGrothendieck.InnerNilpotentPart.SeriesFamilies
