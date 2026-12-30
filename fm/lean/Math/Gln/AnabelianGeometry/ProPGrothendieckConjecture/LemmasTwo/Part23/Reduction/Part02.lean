import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.FiniteOrbits
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Statements.FiniteOrbit

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
open ProPGrothendieck.IR ProPGrothendieck.SurfaceGroupOuterActions.C
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q]
def SubgroupPairLayerCondition (U O : Subgroup Q) : Prop := O ≤ U ∧ ∃ k : ℕ, (∀ y ∈ U, y ^ p ^ k ∈ O) ∧ ∀ l : U →* Multiplicative ℤ_[p], Continuous l → ∀ y : U, y.1 ∈ O → (p : ℤ_[p]) ^ k ∣ (l y).toAdd
def NotSolubleOnSomeLayer (G : Subgroup (MulAut Q)) : Prop := ∃ U, IsOpenCharacteristicSubgroup U ∧ ¬ VirtuallySolubleAction.IsVirtuallySolubleOn G {l : Q → ℂ_[p] | IsZeroExtendedHom U l}
variable {p} in
def IsIrreducibleAtCharacter (G : Set (Q → Q)) {O : Subgroup Q} (ψ : O →* ℂ_[p]) : Prop := ∀ W, TwistedCoboundaries ψ ≤ W → W ≤ ContinuousTwistedCocycles ψ → (∀ k ∈ HomologyTrivialStabilizer₂ p G O, ∀ c ∈ W, c ∘ k ∈ W) → W = TwistedCoboundaries ψ ∨ W = ContinuousTwistedCocycles ψ
end
def IrreducibleLayersOfThisForm : Prop := VirtuallySolubleAction.ForAllNormalisersWithoutFiniteOrbit fun p _ Q _ _ _ G U₀ => ¬ VirtuallySolubleAction.IsVirtuallySolubleOn G {l : Q → ℂ_[p] | IsZeroExtendedHom U₀ l} → ∃ O, IsOpenCharacteristicSubgroup O ∧ SubgroupPairLayerCondition p ⊤ O ∧ ActsIrreduciblyOnLayer p (IR.cs G) O
def TL : Prop := SO.ForallSurfaceGroups fun p _ Y => SO.FiniteOrbits₃.ForallProfiniteActions Y.Q fun _ _ _ α => (∀ z, SO.FiniteOrbits₃.HasFiniteCyclicOrbit α z → z = 1) → NotSolubleOnSomeLayer p α.range → ∀ U : OpenSubgroup Y.Q, ∃ O : OpenSubgroup Y.Q, SubgroupPairLayerCondition p U.toSubgroup O ∧ ActsIrreduciblyOnLayer p (IR.cs α.range) O.toSubgroup
def IrreducibleOffFinitelyManyWalls : Prop := SO.ForallSurfaceGroups fun p _ Y => SO.FiniteOrbits₃.ForallProfiniteActions Y.Q fun _ _ _ α => ∀ O : OpenSubgroup Y.Q, ActsIrreduciblyOnLayer p (IR.cs α.range) O.toSubgroup → ∃ S : Finset O.toSubgroup, (∀ y ∈ S, ∃ l : O.toSubgroup →* Multiplicative ℤ_[p], Continuous l ∧ l y ≠ 1) ∧
  ∀ ψ : O.toSubgroup →* ℂ_[p], IsLocallyConstant ψ → (∀ y ∈ S, ψ y ≠ 1) → IsIrreducibleAtCharacter (IR.cs α.range) ψ
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
