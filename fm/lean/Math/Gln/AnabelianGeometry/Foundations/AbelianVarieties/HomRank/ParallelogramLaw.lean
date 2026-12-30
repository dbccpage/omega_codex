import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.QuotientHomomorphisms

namespace PadicSections.G.ZarhinThetaJacobians

theorem quadratic_of_parallelogram_law_holds : ParallelogramBiadditivity := by
  intro G _ q hq a a' b b'
  have h0 : q 0 = 0 := by
    have := hq 0 0
    simp at this
    linarith
  have hneg : ∀ x : G, q (-x) = q x := by
    intro x
    have := hq 0 x
    simp at this
    linarith
  have hsymm : ∀ x y : G, q (x + y) - q (x - y) = q (y + x) - q (y - x) := by
    intro x y
    rw [add_comm x y, ← hneg (y - x), neg_sub]
  have hodd : ∀ x y : G, q (-x + y) - q (-x - y) = -(q (x + y) - q (x - y)) := by
    intro x y
    have e1 : -x + y = -(x - y) := by abel
    have e2 : -x - y = -(x + y) := by abel
    rw [e1, e2, hneg, hneg]
    ring
  have hstar : ∀ x x' y : G, (q (x + x' + y) - q (x + x' - y)) + (q (x - x' + y) - q (x - x' - y))
      = 2 * (q (x + y) - q (x - y)) := by
    intro x x' y
    have h1 := hq (x + y) x'
    have h2 := hq (x - y) x'
    have e1 : x + y + x' = x + x' + y := by abel
    have e2 : x + y - x' = x - x' + y := by abel
    have e3 : x - y + x' = x + x' - y := by abel
    have e4 : x - y - x' = x - x' - y := by abel
    rw [e1, e2] at h1
    rw [e3, e4] at h2
    linarith
  have hadd : ∀ x x' y : G, q (x + x' + y) - q (x + x' - y)
      = (q (x + y) - q (x - y)) + (q (x' + y) - q (x' - y)) := by
    intro x x' y
    have s1 := hstar x x' y
    have s2 := hstar x' x y
    have e1 : x' + x = x + x' := add_comm _ _
    have e2 : x' - x = -(x - x') := by abel
    have o := hodd (x - x') y
    rw [e1] at s2
    rw [e2] at s2
    linarith
  refine ⟨hadd a a' b, ?_⟩
  have := hadd b b' a
  rw [hsymm a (b + b'), hsymm a b, hsymm a b']
  linarith

end PadicSections.G.ZarhinThetaJacobians
