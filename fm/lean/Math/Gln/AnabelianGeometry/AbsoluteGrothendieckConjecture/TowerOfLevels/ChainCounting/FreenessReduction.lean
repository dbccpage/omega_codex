import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.Count02

namespace AbsoluteGrothendieck.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} (Φ : Fam A)

def chainStabiliser₅ (hNL : LevelMatricesCocycle p) (y : ∀ l, Φ.J l → Φ.C 0) : Subgroup X.F := ⨅ l, pointStabiliser Φ hNL l (y l) 0

theorem mem_chainStabiliser_iff₂ (hNL : LevelMatricesCocycle p) (y : ∀ l, Φ.J l → Φ.C 0) (v : X.F) :
    v ∈ chainStabiliser₅ Φ hNL y ↔ v ∈ Φ.V 0 ∧ ∀ l, Φ.nF l v (y l) = y l := by
  simp only [chainStabiliser₅, Subgroup.mem_iInf, mem_pointStabiliser_iff]
  exact ⟨fun h => ⟨(h 0).1, fun l => (h l).2⟩, fun h l => ⟨h.1, h.2 l⟩⟩

theorem isClosed_chainStabiliser₅ (hNL : LevelMatricesCocycle p) (y : ∀ l, Φ.J l → Φ.C 0) : IsClosed (chainStabiliser₅ Φ hNL y : Set X.F) := by
  rw [chainStabiliser₅, Subgroup.coe_iInf]
  exact isClosed_iInter fun l => isClosed_pointStabiliser Φ hNL (Nat.zero_le l) (y l)

theorem free_iff_chainStabiliser_eq_bot₅ (hNL : LevelMatricesCocycle p) (y : ∀ l, Φ.J l → Φ.C 0) : Free Φ y ↔ chainStabiliser₅ Φ hNL y = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  exact ⟨fun h v hv => h v ((mem_chainStabiliser_iff₂ Φ hNL y v).mp hv).1 ((mem_chainStabiliser_iff₂ Φ hNL y v).mp hv).2,
    fun h v hv hy => h v ((mem_chainStabiliser_iff₂ Φ hNL y v).mpr ⟨hv, hy⟩)⟩

variable (p) in
def limitSubgroupInProcyclic (hNL : LevelMatricesCocycle p) : Prop := ∀ (X : Ctx p) (A : Arith X), G0 X → ∃ κ : Kap X, ∀ Φ : Fam A, Φ.Big κ →
    ∀ a y, Φ.Chain a y → ∃ c : X.F, chainStabiliser₅ Φ hNL y ≤ Cyc c

variable (p) in
def procyclicLimitSubgroupTrivial (hNL : LevelMatricesCocycle p) : Prop := ∀ (X : Ctx p) (A : Arith X), G0 X → ∃ κ : Kap X, ∀ Φ : Fam A, Φ.Big κ →
    ∀ a y, Φ.Chain a y → ∀ c : X.F, chainStabiliser₅ Φ hNL y ≤ Cyc c → chainStabiliser₅ Φ hNL y = ⊥

theorem freeness_of_procyclicLimitSubgroupTrivial (hNL : LevelMatricesCocycle p) (hE : limitSubgroupInProcyclic p hNL) (hD : procyclicLimitSubgroupTrivial p hNL) : FreenessStatement p := by
  intro X A hG
  obtain ⟨κ1, h1⟩ := hE X A hG
  obtain ⟨κ2, h2⟩ := hD X A hG
  refine ⟨fun M0 z M => max (κ1 M0 z M) (κ2 M0 z M), fun Φ hB a y hy => ?_⟩
  have hB1 : Φ.Big κ1 := fun l => (le_max_left _ _).trans (hB l)
  have hB2 : Φ.Big κ2 := fun l => (le_max_right _ _).trans (hB l)
  obtain ⟨c, hc⟩ := h1 Φ hB1 a y hy
  exact (free_iff_chainStabiliser_eq_bot₅ Φ hNL y).mpr (h2 Φ hB2 a y hy c hc)

end
end AbsoluteGrothendieck.LevelTower.Cn
