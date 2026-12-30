import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.DualityStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.SenOperatorExistence.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspCover.MarkedGroup

namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
variable (p : ℕ) [Fact p.Prime]

def P1_Cut : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] (ρ : H0 →* MulAut F), Ctx p ρ →
    ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T → Tgt p ρ T →
    (∀ (D : Set (ℕ × ℕ)) (b : ℕ), Adm D b → FallingFactorialKillsQuotientBidegree p ρ T D (b + 2) → FallingFactorialKillsBidegree p ρ T D (b + 2)) →
    FallingFactorialKillsBidegree p ρ T (TotalAndWeightOneDegreeBelow 2 1) 2 → ∀ j : ℕ, FallingFactorialKillsBidegree p ρ T (TotalAndWeightOneDegreeBelow j 1) 2
def P2_Cut : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] (ρ : H0 →* MulAut F), Ctx p ρ →
    ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T → Tgt p ρ T →
    (∀ (D : Set (ℕ × ℕ)) (b : ℕ), Adm D b → FallingFactorialKillsQuotientBidegree p ρ T D (b + 2) → FallingFactorialKillsBidegree p ρ T D (b + 2)) →
    (∀ j : ℕ, FallingFactorialKillsBidegree p ρ T (D2 j 2) 3) → ∀ j : ℕ, FallingFactorialKillsBidegree p ρ T (TotalAndWeightOneDegreeBelow j 2) 3

theorem jp_of_ja_of_annihilatedSpaceStructure (hC : CappedGroupContext p) (hW : AnnihilatedSpaceStructure p) (hJ : ClosedToFreeJetTransfer p) : JetLiftingLemma p := by
  intro B c hn hx T hT hG D b hD hM V hV hVo hN f hf
  obtain ⟨W, -, h1, h2, h3, h4⟩ := hW B c hn hx T hT (hC B c) hG V hV hVo hN D b hD
  rw [← h4] at hf
  exact hJ B c hn hx T hT (hC B c) W (b + 1) h1 h2 h3 (fun g hg hk => hM V hV hVo hN g (h4 ▸ hg) hk) f hf

theorem admissible_first_order_degrees : Adm (TotalDegreeBelow 1) 0 := by
  refine ⟨by omega, ?_, ?_, 1, one_pos, le_rfl, ?_⟩
  · rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨h1, h2⟩ h3
    simp only [TotalDegreeBelow, Set.mem_ofPred_eq] at *
    omega
  · rintro ⟨a, b⟩ h3
    simp only [TotalDegreeBelow, Set.mem_ofPred_eq] at *
    omega
  · intro a ha
    simp only [TotalDegreeBelow, Set.mem_ofPred_eq]
    omega

theorem firstOrderJetsGiveAllJets_of_steps (hC : CappedGroupContext p) (hO : FirstReductionStatement p) (hG : DerivativeOnTarget p) (hJ : JetLiftingLemma p) (hW : SenOperatorJetWeights p)
    (hP : PuncturedGroupHomConditions p) (hO1 : OrderTwoFirstStep p) (h1 : P1_Cut p) (hO2 : OrderTwoSecondStep p) (h2 : P2_Cut p) (h3 : P3_Cut p)
    (hE : FinalStep p) : FirstOrderJetsGiveAllJets p := by
  intro B s hs hsym hJ1
  obtain ⟨c, hn, hx⟩ := ClosedSurfaceGroupGalois.OneCuspCover.exists_one_cusp_marked_group p B
  have hc := hC B c
  obtain ⟨T, hT⟩ := SenOperatorOnFunctions.SenOperatorExistence.ext_main p hc.1.1 c.F (ac p c.ρ)
  have m1 := hO B c hn hx T hT hJ1
  have tg := hG B.H0 c.F c.ρ hc T hT m1
  have jp := hJ B c hn hx T hT tg
  have c1 := jp _ 0 admissible_first_order_degrees m1
  have ph := hP B c hn hx s hs hsym (hW B c hn hx T hT c1)
  have p1 := h1 B.H0 c.F c.ρ hc T hT tg jp (hO1 B.H0 c.F c.ρ hc T hT ph c1)
  have p2 := h2 B.H0 c.F c.ρ hc T hT tg jp (hO2 B.H0 c.F c.ρ hc T hT ph tg p1)
  exact hE B c hn hx T hT fun j => h3 B.H0 c.F c.ρ hc T hT j (p1 j) (p2 j)

end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves
