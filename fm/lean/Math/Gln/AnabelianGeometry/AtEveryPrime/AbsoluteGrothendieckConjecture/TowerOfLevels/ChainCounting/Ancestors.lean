import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.Ancestors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Defs


namespace AbsoluteGrothendieck.W77.ChainCounting
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.W77 Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

def ancestorAtLevel₄AtEveryPrime {m : ℕ} (x : Φ.I m) (j : ℕ) (hj : j ≤ m) : Φ.I j :=
  if h : j = m then Fin.cast (by rw [h]) x else Φ.par j (ancestorAtLevel₄AtEveryPrime x (j + 1) (by omega))
termination_by m - j

theorem ancestor_self_level_atEveryPrime {m : ℕ} (x : Φ.I m) (h : m ≤ m) : ancestorAtLevel₄AtEveryPrime Φ x m h = x := by
  rw [ancestorAtLevel₄AtEveryPrime]; simp

theorem ancestor_eq_parent_ancestor_succ_atEveryPrime {m : ℕ} (x : Φ.I m) (j : ℕ) (hj : j < m) :
    ancestorAtLevel₄AtEveryPrime Φ x j hj.le = Φ.par j (ancestorAtLevel₄AtEveryPrime Φ x (j + 1) hj) := by
  rw [ancestorAtLevel₄AtEveryPrime]; simp [hj.ne]

theorem ancestor_map_comm_atEveryPrime {i m : ℕ} (T : ∀ l, Φ.I l → Φ.I l) (hT : ∀ l, i ≤ l → ∀ x', Φ.par l (T (l + 1) x') = T l (Φ.par l x'))
    (x : Φ.I m) : ∀ e j, j + e = m → i ≤ j → ∀ hj : j ≤ m, ancestorAtLevel₄AtEveryPrime Φ (T m x) j hj = T j (ancestorAtLevel₄AtEveryPrime Φ x j hj) := by
  intro e
  induction e with
  | zero =>
    intro j hj _ h
    obtain rfl : j = m := by simpa using hj
    rw [ancestor_self_level_atEveryPrime, ancestor_self_level_atEveryPrime]
  | succ e ih =>
    intro j hj hi h
    have hlt : j < m := by omega
    rw [ancestor_eq_parent_ancestor_succ_atEveryPrime Φ _ j hlt, ancestor_eq_parent_ancestor_succ_atEveryPrime Φ _ j hlt, ih (j + 1) (by omega) (by omega) hlt, hT j hi]

end

end AbsoluteGrothendieck.W77.ChainCounting
