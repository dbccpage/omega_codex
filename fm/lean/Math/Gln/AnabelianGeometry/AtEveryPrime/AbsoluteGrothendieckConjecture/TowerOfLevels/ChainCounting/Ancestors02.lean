import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.Ancestors02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Defs02


namespace AbsoluteGrothendieck.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

def ancestorAtLevel₅AtEveryPrime {m : ℕ} (x : Φ.I m) (j : ℕ) (hj : j ≤ m) : Φ.I j :=
  if h : j = m then Fin.cast (by rw [h]) x else Φ.par j (ancestorAtLevel₅AtEveryPrime x (j + 1) (by omega))
termination_by m - j

theorem ancestorAtLevel_self₄_atEveryPrime {m : ℕ} (x : Φ.I m) (h : m ≤ m) : ancestorAtLevel₅AtEveryPrime Φ x m h = x := by
  rw [ancestorAtLevel₅AtEveryPrime]; simp

theorem ancestorAtLevel_of_lt₃_atEveryPrime {m : ℕ} (x : Φ.I m) (j : ℕ) (hj : j < m) :
    ancestorAtLevel₅AtEveryPrime Φ x j hj.le = Φ.par j (ancestorAtLevel₅AtEveryPrime Φ x (j + 1) hj) := by
  rw [ancestorAtLevel₅AtEveryPrime]; simp [hj.ne]

theorem ancestorAtLevel_map_comm_atEveryPrime {i m : ℕ} (T : ∀ l, Φ.I l → Φ.I l) (hT : ∀ l, i ≤ l → ∀ x', Φ.par l (T (l + 1) x') = T l (Φ.par l x'))
    (x : Φ.I m) : ∀ e j, j + e = m → i ≤ j → ∀ hj : j ≤ m, ancestorAtLevel₅AtEveryPrime Φ (T m x) j hj = T j (ancestorAtLevel₅AtEveryPrime Φ x j hj) := by
  intro e
  induction e with
  | zero =>
    intro j hj _ h
    obtain rfl : j = m := by simpa using hj
    rw [ancestorAtLevel_self₄_atEveryPrime, ancestorAtLevel_self₄_atEveryPrime]
  | succ e ih =>
    intro j hj hi h
    have hlt : j < m := by omega
    rw [ancestorAtLevel_of_lt₃_atEveryPrime Φ _ j hlt, ancestorAtLevel_of_lt₃_atEveryPrime Φ _ j hlt, ih (j + 1) (by omega) (by omega) hlt, hT j hi]

end

end AbsoluteGrothendieck.LevelTower.Cn
