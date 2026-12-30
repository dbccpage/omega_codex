import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.WeightOneDefs
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup


noncomputable section

namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open ProPGrothendieck.SenTheoryCharts (Qb)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys Cusp)
open AbsoluteGrothendieck.LevelTreeComparison (Op cj)

def AAAtEveryPrime (T : ∀ (p : ℕ) [Fact p.Prime] (Q E : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E], (Q →* E) → (E →* MulAut Q) → (E → padicAbsGaloisGroup p) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q E : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (j : Q →* E) κ (r : E →* padicAbsGaloisGroup p), 2 ≤ p → Continuous j → Function.Injective j → Continuous r → IsOpen (r.range : Set (padicAbsGaloisGroup p)) → r.comp j = 1 →
    (∀ e q, j (κ e q) = e * j q * e⁻¹) → (∀ e, r e = 1 → ∃ q, κ e = MulAut.conj q) → T p Q E j κ r

def H1AtEveryPrime : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroupAtEveryPrime p) (Z : AcAtEveryPrime Y) A, Z.Lo A → Z.HasWeightsZeroOne₂ A → (W1 p Z.κ Z.pr A ↔ Z.HoldsNearOne A Z.H2) ∧ ((Z.HoldsNearOne A fun e => Z.pr e ∈ padicInertiaSubgroup p → Z.H2 e) → Z.HoldsNearOne A Z.H2)

def L0AtEveryPrime : Prop := AAAtEveryPrime fun p _ Q _ _ _ _ _ _ _ κ r => ∀ g (a b : Fin g → Q), ProP p Q → IsProPSurfaceGroup p a b → HasWeightsZeroOneAlong p (κ ·) r Set.univ → W1 p κ r Set.univ → (∀ y, MaxCyc y → ¬ HasFiniteOrbitUnder κ Set.univ y) → ActsAsOnCurve p κ r Set.univ {p} {{1}}

def LocalConverseWeightsAtEveryPrime : Prop := AAAtEveryPrime fun p _ _ _ _ _ _ _ _ _ κ r => ∀ 𝓘, ActsAsOnCurve p κ r Set.univ {p} 𝓘 → HasWeightsZeroOneAlong p (κ ·) r Set.univ ∧ W1 p κ r Set.univ ∧ ∀ y, MaxCyc y → y ∉ ⋃₀ 𝓘 → ¬ HasFiniteOrbitUnder κ Set.univ y

end ProPGrothendieck.MarkedSurfaceGroups
