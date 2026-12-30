import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.StableChains.Defs02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Defs02


namespace AbsoluteGrothendieck.LevelTower.ScAtEveryPrime
open AbsoluteGrothendieck.LevelTower.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

structure sc_B0 {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) where
  M : ModAtEveryPrime X
  z : PtAtEveryPrime M
  full : M.IsFull
  alg : z.Alg A
  lev : z.Level
  n3 : ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → V ≤ M.V → L1.N3AtEveryPrime X V
  E0 : Subgroup (ArithSemidirectProduct₂AtEveryPrime A)
  U0 : Subgroup (padicAbsGaloisGroup p)
  U0_open : IsOpen (U0 : Set (padicAbsGaloisGroup p))
  U0_le : U0 ≤ A.G1
  mem0 : ∀ e : ArithSemidirectProduct₂AtEveryPrime A, e ∈ E0 ↔ e.left ∈ M.V ∧ glAtEveryPrime e ∈ U0
  law : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U0 → ∀ v ∈ M.V, A.ρ1 u v ∈ M.V ∧
    ∀ j, form (z.c j) (M.ab (A.ρ1 u v)) = chi p u * (u : padicAbsGaloisGroup p) • form (z.c j) (M.ab v)

structure sc_St {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (b : sc_B0 A) where
  M : ModAtEveryPrime X
  z : PtAtEveryPrime M
  full : M.IsFull
  alg : z.Alg A
  N : ArithSemidirectProduct₂AtEveryPrime A → Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]
  N_int : ∀ e ∈ b.E0, ∀ i j, ‖N e i j‖ ≤ 1
  N_eq : ∀ e ∈ b.E0, ∀ v ∈ M.V, cjAtEveryPrime e v ∈ M.V ∧ ∀ i, form (z.c i) (M.ab (cjAtEveryPrime e v)) =
    chi p (glAtEveryPrime e) * ∑ j, N e i j * glAtEveryPrime e • form (z.c j) (M.ab v)

def stableStepOfAnyDepth₂ {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (b : sc_B0 A) : Prop :=
  ∀ (L : sc_St b) (k : ℕ), 1 ≤ k → ∃ (L' : sc_St b) (s : StepAtEveryPrime L.z L'.z), s.k = k ∧ ∀ e ∈ b.E0, s.Blk s (L'.N e)

end

end AbsoluteGrothendieck.LevelTower.ScAtEveryPrime
