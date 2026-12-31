import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.ConverseDefs

noncomputable section
namespace ProPGrothendieck.IR
section
variable {V R : Type} [Group V] [TopologicalSpace V] [CommRing R] [TopologicalSpace R] (ψ : V →* R)
def ContinuousTwistedCocycles : Submodule R (V → R) := Submodule.span R {c | Continuous c ∧ ∀ u v, c (u * v) = c u + ψ u * c v}
def TwistedCoboundaries : Submodule R (V → R) := Submodule.span R {fun u => ψ u - 1}
end
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (G : Set (Q → Q)) (O : Subgroup Q)
def HomologyTrivialStabilizer₂ : Set (O → O) := {k | (∃ c ∈ G, ∀ y, (k y : Q) = c y) ∧ ∀ l : O →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (k y) = l y}
def ActsIrreduciblyOnLayer : Prop := ∃ ψ : O →* ℂ_[p], Continuous ψ ∧ ψ ≠ 1 ∧ ∀ W, TwistedCoboundaries ψ ≤ W → W ≤ ContinuousTwistedCocycles ψ → (∀ k ∈ HomologyTrivialStabilizer₂ p G O, ∀ c ∈ W, c ∘ k ∈ W) → W = TwistedCoboundaries ψ ∨ W = ContinuousTwistedCocycles ψ
def IrreducibleOnCofinalLayers : Prop := ∀ U : OpenSubgroup Q, ∃ O ≤ U, (∀ k : MulAut Q, Continuous k → ∀ y ∈ O, k y ∈ O) ∧ ActsIrreduciblyOnLayer p G O.toSubgroup
end
def ForallClosedSurfaceGroupSetting (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (T : ℕ → Cardinal → (_ _ _ : Prop) → Prop) : Prop := MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q E _ _ F _ _ _ _ _ _ j π => ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b →
  (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → SurfaceActionLimitTower.ActsCyclotomicallyOnSecondHomology p j π a b → T g (Algebra.trdeg K F) (IrreducibleOnCofinalLayers p {k | ∃ e, π e ∈ Ge F ∧ ∀ y, j (k y) = e * j y * e⁻¹}) (SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π)
    ((j.range ⊔ Subgroup.centralizer (j.range : Set E)).relIndex ((Ge F).comap π) = 0)
def IrreducibleLayersCriterion : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K], p ≠ 2 → IsSubPadic p K → ForallClosedSurfaceGroupSetting p K fun _ _ s c i => s ↔ c ∧ i
def IrreducibleLayersExample : Prop := ∀ (p : ℕ) [Fact p.Prime] (r d : ℕ), p ≠ 2 → 2 ≤ r → 1 ≤ d → ¬ ForallClosedSurfaceGroupSetting p ℚ_[p] fun g t s _ _ => g = r → t = d → ¬ s
end ProPGrothendieck.IR
