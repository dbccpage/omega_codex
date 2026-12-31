import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.StableChains.Induction02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.StableChains.BaseLevel02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement02


namespace AbsoluteGrothendieck.LevelTower.ScAtEveryPrime
open AbsoluteGrothendieck.LevelTower.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {b : sc_B0 A} (hc : stableStepOfAnyDepth₂ b) (κ : KapAtEveryPrime X)

def sc_kf (L : sc_St b) : ℕ := max 1 (κ b.M b.z L.M)

def sc_next (L : sc_St b) : sc_St b := Classical.choose (hc L (sc_kf κ L) (le_max_left _ _))

def sc_step (L : sc_St b) : StepAtEveryPrime L.z (sc_next hc κ L).z :=
  Classical.choose (Classical.choose_spec (hc L (sc_kf κ L) (le_max_left _ _)))

theorem sc_step_spec (L : sc_St b) : (sc_step hc κ L).k = sc_kf κ L ∧
    ∀ e ∈ b.E0, (sc_step hc κ L).Blk (sc_step hc κ L) ((sc_next hc κ L).N e) :=
  Classical.choose_spec (Classical.choose_spec (hc L (sc_kf κ L) (le_max_left _ _)))

def sc_seq (l : ℕ) : sc_St b := Nat.rec (sc_L0 b) (fun _ L => sc_next hc κ L) l

theorem sc_seq_le (l : ℕ) : (sc_seq hc κ l).M.V ≤ b.M.V := by
  induction l with
  | zero => exact le_rfl
  | succ l ih => exact fun v hv => ih (((sc_step hc κ (sc_seq hc κ l)).hV v).1 hv).1

def sc_mk : ScAtEveryPrime A where
  M l := (sc_seq hc κ l).M
  z l := (sc_seq hc κ l).z
  s l := sc_step hc κ (sc_seq hc κ l)
  full l := (sc_seq hc κ l).full
  kpos l := by rw [(sc_step_spec hc κ _).1]; exact le_max_left _ _
  alg l := (sc_seq hc κ l).alg
  lev0 := b.lev
  E0 := b.E0
  U0 := b.U0
  U0_open := b.U0_open
  mem0 := b.mem0
  N l := (sc_seq hc κ l).N
  N_int l := (sc_seq hc κ l).N_int
  N_eq l := (sc_seq hc κ l).N_eq
  N_zero _ _ := rfl
  N_blk l := (sc_step_spec hc κ (sc_seq hc κ l)).2
  n3 l := b.n3 _ (sc_seq hc κ l).M.ex.1 (sc_seq_le hc κ l)

theorem sc_mk_big : (sc_mk hc κ).Big κ := fun l => by
  change κ b.M b.z (sc_seq hc κ l).M ≤ (sc_step hc κ (sc_seq hc κ l)).k
  rw [(sc_step_spec hc κ _).1]
  exact le_max_right _ _

end

theorem sc_ScEx_of_core (hcore : ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (b : sc_B0 A), stableStepOfAnyDepth₂ b) :
    StableStepChainsExistAtEveryPrime p := fun X A M z h1 h2 h3 h4 κ => by
  obtain ⟨b, hb⟩ := sc_b0 A M z h1 h2 h3 h4
  exact ⟨sc_mk (hcore X A b) κ, sc_mk_big (hcore X A b) κ, hb⟩

end

end AbsoluteGrothendieck.LevelTower.ScAtEveryPrime
