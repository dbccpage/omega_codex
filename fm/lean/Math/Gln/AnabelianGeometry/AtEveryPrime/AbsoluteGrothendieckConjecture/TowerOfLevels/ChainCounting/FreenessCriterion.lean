import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.FreenessCriterion
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.FreeChainStabilizer


namespace AbsoluteGrothendieck.W77.ChainCounting
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.W77 Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

def chainStabilizer₂AtEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) (y : ∀ l, Φ.J l → Φ.C 0) : Subgroup X.F := ⨅ l, pointStabilizer₂AtEveryPrime Φ hNL l (y l) 0

theorem mem_chainStabilizer₂_atEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) (y : ∀ l, Φ.J l → Φ.C 0) (v : X.F) :
    v ∈ chainStabilizer₂AtEveryPrime Φ hNL y ↔ v ∈ Φ.V 0 ∧ ∀ l, Φ.nF l v (y l) = y l := by
  simp only [chainStabilizer₂AtEveryPrime, Subgroup.mem_iInf, mem_pointStabilizer_atEveryPrime]
  exact ⟨fun h => ⟨(h 0).1, fun l => (h l).2⟩, fun h l => ⟨h.1, h.2 l⟩⟩

theorem isClosed_chainStabilizer₂_atEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) (y : ∀ l, Φ.J l → Φ.C 0) : IsClosed (chainStabilizer₂AtEveryPrime Φ hNL y : Set X.F) := by
  rw [chainStabilizer₂AtEveryPrime, Subgroup.coe_iInf]
  exact isClosed_iInter fun l => isClosed_pointStabilizer_atEveryPrime Φ hNL (Nat.zero_le l) (y l)

theorem free_iff_chainStabilizer_eq_bot₂_atEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) (y : ∀ l, Φ.J l → Φ.C 0) : FreeAtEveryPrime Φ y ↔ chainStabilizer₂AtEveryPrime Φ hNL y = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  exact ⟨fun h v hv => h v ((mem_chainStabilizer₂_atEveryPrime Φ hNL y v).mp hv).1 ((mem_chainStabilizer₂_atEveryPrime Φ hNL y v).mp hv).2,
    fun h v hv hy => h v ((mem_chainStabilizer₂_atEveryPrime Φ hNL y v).mpr ⟨hv, hy⟩)⟩

variable (p) in
def limitSubgroupInProcyclicAtEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), G0AtEveryPrime X → ∃ κ : KapAtEveryPrime X, ∀ Φ : FamAtEveryPrime A, Φ.Big κ →
    ∀ a y, Φ.Chain a y → ∃ c : X.F, chainStabilizer₂AtEveryPrime Φ hNL y ≤ Cyc c

variable (p) in
def procyclicLimitSubgroupTrivialAtEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), G0AtEveryPrime X → ∃ κ : KapAtEveryPrime X, ∀ Φ : FamAtEveryPrime A, Φ.Big κ →
    ∀ a y, Φ.Chain a y → ∀ c : X.F, chainStabilizer₂AtEveryPrime Φ hNL y ≤ Cyc c → chainStabilizer₂AtEveryPrime Φ hNL y = ⊥

theorem freeness_of_procyclic_trivial₅_atEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) (hE : limitSubgroupInProcyclicAtEveryPrime p hNL) (hD : procyclicLimitSubgroupTrivialAtEveryPrime p hNL) : FreenessStatementAtEveryPrime p := by
  intro X A hG
  obtain ⟨κ1, h1⟩ := hE X A hG
  obtain ⟨κ2, h2⟩ := hD X A hG
  refine ⟨fun M0 z M => max (κ1 M0 z M) (κ2 M0 z M), fun Φ hB a y hy => ?_⟩
  have hB1 : Φ.Big κ1 := fun l => (le_max_left _ _).trans (hB l)
  have hB2 : Φ.Big κ2 := fun l => (le_max_right _ _).trans (hB l)
  obtain ⟨c, hc⟩ := h1 Φ hB1 a y hy
  exact (free_iff_chainStabilizer_eq_bot₂_atEveryPrime Φ hNL y).mpr (h2 Φ hB2 a y hy c hc)

end

end AbsoluteGrothendieck.W77.ChainCounting
