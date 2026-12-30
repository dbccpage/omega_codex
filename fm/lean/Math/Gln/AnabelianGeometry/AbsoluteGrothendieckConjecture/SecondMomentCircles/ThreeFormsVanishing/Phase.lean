import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.ScalarInvariantDistribution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.LatticeDistributions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.OrbitSums
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.PrincipalUnits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.StationaryPhase

namespace AbsoluteGrothendieck.SecondMomentDistributions.ThreeFormsVanishing
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
open Classical
variable (p : ℕ) [Fact p.Prime]

theorem lt_p_pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos

theorem lt_one_le_p : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le

theorem invPrimePow_antitone₂ {m n : ℕ} (h : m ≤ n) : InvPrimePow₂ p n ≤ InvPrimePow₂ p m := by
  unfold InvPrimePow₂
  exact zpow_le_zpow_right₀ (lt_one_le_p p) (by omega)

theorem lt_cell_eq {ι : Type} [Fintype ι] (n : ℕ) (a : Lat p ι) :
    cell p n a = Metric.closedBall a (InvPrimePow₂ p n) := by
  ext x
  simp only [cell, Set.mem_ofPred_eq, Metric.mem_closedBall]
  rw [dist_pi_le_iff (by unfold InvPrimePow₂; positivity)]
  simp only [dist_eq_norm]

theorem lt_cell_clopen {ι : Type} [Fintype ι] (n : ℕ) (a : Lat p ι) :
    IsClopen (cell p n a) := by
  rw [lt_cell_eq]
  exact IsUltrametricDist.isClopen_closedBall a (by unfold InvPrimePow₂; have := lt_p_pos p; positivity)

theorem lt_cell_U2 (N : ℕ) (hN : 2 ≤ N) (y : Lat p (Fin 3)) (hy : y ∈ cell p N (fun _ => 1))
    (i : Fin 3) : y i ∈ U2 p := by
  have h1 := hy i
  have h2 := invPrimePow_antitone₂ p hN
  simp only [U2, Set.mem_ofPred_eq]
  have : InvPrimePow₂ p 2 = (p : ℝ) ^ (-2 : ℤ) := by unfold InvPrimePow₂; norm_num
  linarith

theorem log_continuousOn_principalUnits (lg : ℤ_[p] → ℤ_[p])
    (h3 : ∀ u ∈ U2 p, ∀ v ∈ U2 p, ‖lg u - lg v‖ = (p : ℝ) ^ 2 * ‖u - v‖) :
    ContinuousOn lg (U2 p) := by
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  have hp : (0 : ℝ) < (p : ℝ) ^ 2 := by have := lt_p_pos p; positivity
  refine ⟨ε / (p : ℝ) ^ 2, div_pos hε hp, fun a ha had => ?_⟩
  rw [dist_eq_norm, h3 a ha b hb]
  rw [dist_eq_norm] at had
  calc (p : ℝ) ^ 2 * ‖a - b‖ < (p : ℝ) ^ 2 * (ε / (p : ℝ) ^ 2) := by gcongr
    _ = ε := by have hp0 : (p : ℝ) ≠ 0 := (lt_p_pos p).ne'; field_simp

def lt_phase (lg : ℤ_[p] → ℤ_[p]) (α : Fin 3 → ℤ_[p]) (N : ℕ) (y : Lat p (Fin 3)) : ℤ_[p] :=
  if y ∈ cell p N (fun _ => 1) then ∑ i, α i * lg (y i) else 0

theorem lt_phase_cont (lg : ℤ_[p] → ℤ_[p])
    (h3 : ∀ u ∈ U2 p, ∀ v ∈ U2 p, ‖lg u - lg v‖ = (p : ℝ) ^ 2 * ‖u - v‖)
    (α : Fin 3 → ℤ_[p]) (N : ℕ) (hN : 2 ≤ N) : Continuous (lt_phase p lg α N) := by
  have hc := lt_cell_clopen p N (fun _ : Fin 3 => (1 : ℤ_[p]))
  unfold lt_phase
  apply continuous_if
  · intro a ha
    have : frontier (cell p N (fun _ : Fin 3 => (1 : ℤ_[p]))) = ∅ := hc.frontier_eq
    simp only [Set.ofPred_mem_eq] at ha
    rw [this] at ha
    exact absurd ha (Set.notMem_empty a)
  · simp only [Set.ofPred_mem_eq]
    rw [hc.isClosed.closure_eq]
    apply continuousOn_finsetSum
    intro i _
    apply ContinuousOn.mul continuousOn_const
    exact (log_continuousOn_principalUnits p lg h3).comp (continuous_apply i).continuousOn
      (fun y hy => lt_cell_U2 p N hN y hy i)
  · exact continuousOn_const

end
end AbsoluteGrothendieck.SecondMomentDistributions.ThreeFormsVanishing
