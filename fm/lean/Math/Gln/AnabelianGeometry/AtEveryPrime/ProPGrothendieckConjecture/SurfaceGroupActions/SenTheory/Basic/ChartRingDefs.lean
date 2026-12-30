import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ChartRingDefs
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology

def RRaAtEveryPrime : Prop := ForAllCharts₂AtEveryPrime fun p _ X c => ∀ R : Subring X.Ω, (∀ f, f ∈ R ↔ f ∈ ℚ_[p]⟮X.c (X.ζ c.a), c.τ 0⟯ ∧ c.Bd f 1) → IsNoetherianRing R ∧
  ∀ m : Ideal R, m.IsMaximal → ∃ w ∈ m, Prime w ∧ IsPrincipalIdealRing (R ⧸ Ideal.span {w})

def APaAtEveryPrime : Prop := ForAllCharts₂AtEveryPrime fun _ _ X c => ∀ S (M : NNReal) (G : Subgroup X.Au), G = X.PointwiseFixingSubgroup {X.c (X.ζ c.a), c.τ 0} → c.IsFiniteStableSet S → (∀ V ∈ c.Y, ∀ s ∈ G ⊓ X.PointwiseFixingSubgroup X.ConstantField₃, s • V = V → s ∈ X.PointwiseFixingSubgroup S) →
  (∀ w, c.LiesOverEnd w → ∀ I : Subgroup X.Au, (∀ s, s ∈ I ↔ s ∈ G ∧ ∀ x, w x ≤ 1 → w (s x - x) < 1) → ∃ x, T1 I (X.PointwiseFixingSubgroup S) x ∧ w x ≤ M * ‖X.ζ c.a - 1‖₊) →
  ∃ (n : ℕ) (a b : Fin n → X.Ω) (x : X.Ω), T1 G (X.PointwiseFixingSubgroup S) x ∧ c.Bd x M ∧
  (∀ i, c.Bd (a i) M ∧ c.Bd (b i) 1 ∧ ∀ s ∈ G ⊓ X.PointwiseFixingSubgroup S, s (a i) = a i ∧ s (b i) = b i) ∧ ∀ s ∈ G, (s ∈ X.PointwiseFixingSubgroup S → ∑ i, b i * s (a i) = 1) ∧ (s ∉ X.PointwiseFixingSubgroup S → ∑ i, b i * s (a i) = 0)

def CyclotomicTowerTraceAlmostSurjectiveAtEveryPrime : Prop := ∀ (p : ℕ) [Fact p.Prime], 2 ≤ p → ∀ (J N : Subgroup (padicAbsGaloisGroup p)) (U : OpenSubgroup (padicAbsGaloisGroup p)) (M : ℝ), J ≤ padicInertiaSubgroup p ⊓ padicCyclotomicChar.ker → J ⊓ U.1 ≤ N → 1 < M →
  ∃ x : Qb p, T1 J N x ∧ ‖x‖ ≤ M

end ProPGrothendieck.SenTheoryCharts
