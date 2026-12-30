import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SolubleCaseStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GeometricOrbitsStatement

namespace ProPGrothendieck.SO.A
open Multiplicative
def IsInfiniteTwistedPairMultiplier {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} (τ : Multiplicative ℤ_[p] →* MulAut Y.Q) (s : MulAut Y.Q) (q u : ℤ_[p]ˣ) : Prop := (Continuous fun z : _ × Y.Q => τ z.1 z.2) ∧ HasMultiplier₂ s u ∧ ¬ IsOfFinOrder q ∧
  s * τ (ofAdd 1) * s⁻¹ * (τ (ofAdd q.1))⁻¹ ∈ In Y ∧ ∀ n : ℕ, n ≠ 0 → τ (ofAdd 1) ^ n ∉ In Y
def CyclicClassFiniteOrbit : Prop := ForallSurfaceGroups fun _ _ Y => ∀ τ (s : MulAut Y.Q) q u, IsInfiniteTwistedPairMultiplier τ s q u → ∃ x ≠ 1, ∃ n ≠ 0, ∀ k, k = s ∨ k = τ (ofAdd 1) → ∃ g : Y.Q, (k ^ (n : ℕ)) x ∈ (Subgroup.zpowers (g * x * g⁻¹)).topologicalClosure
def L0 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K], p ≠ 2 → IR.SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ K ∨ (⊤ : IntermediateField ℚ K).FG → MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q E _ _ F _ _ _ _ _ _ j π => ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b →
  (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → (j.range ⊔ Subgroup.centralizer (j.range : Set E)).relIndex ((Ge F).comap π) = 0 → (SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π ↔ SurfaceActionLimitTower.HasNoFiniteCyclicOrbit j)
def L1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k], p ≠ 2 → Cardinal.mk k ≤ Cardinal.continuum → MarkedSurfaceGroups.ForallProfiniteExtension k fun _ Q E _ _ _ _ _ _ _ _ _ j π => ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b →
  (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → (j.range ⊔ Subgroup.centralizer (j.range : Set E)).index = 0 → (SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π ↔ IR.SingleIrreducibleLayer.FiniteSetStabilizerKeepsAction j π ∧ SurfaceActionLimitTower.HasNoFiniteCyclicOrbit j)
def ExistsAffineActionExample : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (τ : _) (s : MulAut Y.Q) (q u : _), IsInfiniteTwistedPairMultiplier τ s q u
end ProPGrothendieck.SO.A
