import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Statement
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart02.StatementPart02
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.Part04


noncomputable section

namespace ProPGrothendieck.MonodromyTensorLemmas.M
open Matrix AbsoluteGrothendieck.MultivariableSenOperator.Stmt ProPGrothendieck.CharacterVariety ProPGrothendieck.MonodromyTensorLemmas.D
open ProPGrothendieck.IR (ContinuousTwistedCocycles TwistedCoboundaries)

section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] (α : E →* MulAut Q)

def HasNoStableSaturatedModuleAtEveryPrime {W : GermWeightData p E} (X : FdAtEveryPrime p W) : Prop := ∀ F, K.IsSaturatedBetween X.ρ X.d F → (∀ e, ∀ w ∈ F, (X.J e).1 *ᵥ (X.σ e ∘ w) ∈ F) → (∀ w ∈ F, K.wg X.ρ w = 0) ∨ ∀ w, X.d ⬝ᵥ w = 0 → w ∈ F

end

def NormalSubgroupSimpleOrScalarAtEveryPrime : Prop := D.ForallLayerChainDataAtEveryPrime fun p _ G _ _ _ X => ∀ N : Subgroup G, N.Normal → N ≤ X.g.ker → (2 * X.U.g - 2) ^ 2 < 2 * (X.h - 2) ^ 2 → HasNoStableSaturatedModuleAtEveryPrime X → VirtuallySolubleAction.HoldsOffFinitelyManyWalls X.τ.ker 1 (IsSimpleUnder (p := p) X.α N) ∨
  ∀ ψ ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p X.U.Q, X.τ.ker ≤ ψ.ker → ψ ≠ 1 → ∀ e ∈ N, ∃ a : ℂ_[p], ∀ c ∈ ContinuousTwistedCocycles ψ, c ∘ X.α e - a • c ∈ TwistedCoboundaries ψ

def PowersToOpenSubgroupsAtEveryPrime : Prop := SO.ForallSurfaceGroupsAtEveryPrime fun p _ Y => ∃ m ≠ 0, ∀ (G : Type) [Group G] [TopologicalSpace G] [MeasureValuedCocycles.Pf G] (α : G →* MulAut Y.Q), (Continuous fun z : G × Y.Q => α z.1 z.2) → ActsThroughProP p α → ∀ ψ ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p Y.Q,
  IsSimpleUnder α ((· ^ m) '' {e | ψ ∘ α e = ψ}) ψ → ∀ O : OpenSubgroup G, IsSimpleUnder α O ψ

def ForAllDiscFamiliesAtEveryPrime (T : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] (W : GermWeightData p G), FdAtEveryPrime p W → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [MeasureValuedCocycles.Pf G] W (X : FdAtEveryPrime p W), Kw p X.α → ActsThroughProP p X.α → T p G W X

def SimpleAtGeneralPointsAtEveryPrime : Prop := ForAllDiscFamiliesAtEveryPrime fun p _ G _ _ _ X => 13 ≤ X.h → (2 * X.U.g - 2) ^ 2 < 2 * (X.h - 2) ^ 2 → HasNoStableSaturatedModuleAtEveryPrime X → VirtuallySolubleAction.HoldsOffFinitelyManyWalls X.τ.ker 1 fun ψ => ∀ O : OpenSubgroup G, IsSimpleUnder (p := p) X.α O ψ

def W6AtEveryPrime : Prop := D.ForallLayerChainDataAtEveryPrime fun _ _ _ _ _ _ X => 2 * X.U.g ≤ X.h + 1 → HasNoStableSaturatedModuleAtEveryPrime X

def LayerFramesAtEveryPrime : Prop := ForAllAutomorphismActionsAtEveryPrime fun p _ Y E _ _ α => (∃ G : OpenSubgroup E, ActsThroughProP p (α.comp G.toSubgroup.subtype) ∧ MulAut.conj.range.comap α ≤ G.toSubgroup) ∧ ∀ (G : OpenSubgroup E) (U : OpenSubgroup Y.Q) h τ, PreservesDisc (h := h) α G τ → 2 ≤ h →
  ∃ (W : GermWeightData p G.toSubgroup) (X : FdAtEveryPrime p W) (φ : X.U.Q ≃ₜ* U.toSubgroup) (i : X.h = h), Kw p X.α ∧ ActsThroughProP p X.α ∧ X.U.g - 1 = U.toSubgroup.index * (Y.g - 1) ∧ (∀ y, (X.τ y).toAdd = (τ (φ y)).toAdd ∘ Fin.cast i ∧ ∀ e, (φ (X.α e y) : Y.Q) = α e (φ y)) ∧
    ∀ ψ : U.toSubgroup →* ℂ_[p], IsSimpleOnOpenSubgroups₂ α _ ψ ↔ ∀ O : OpenSubgroup G.toSubgroup, IsSimpleUnder X.α O (ψ.comp φ.toMulEquiv.toMonoidHom)

end ProPGrothendieck.MonodromyTensorLemmas.M
