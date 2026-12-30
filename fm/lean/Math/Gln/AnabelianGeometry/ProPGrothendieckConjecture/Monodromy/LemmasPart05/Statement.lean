import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart02.StatementPart02

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.M
open Matrix AbsoluteGrothendieck.MultivariableSenOperator.Stmt ProPGrothendieck.CharacterVariety ProPGrothendieck.MonodromyTensorLemmas.D
open ProPGrothendieck.IR (ContinuousTwistedCocycles TwistedCoboundaries)
section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] (α : E →* MulAut Q)
def IsSimpleUnder (N : Set E) (ψ : Q →* ℂ_[p]) : Prop := ∀ F, TwistedCoboundaries ψ ≤ F → F ≤ ContinuousTwistedCocycles ψ → (∀ e ∈ N, ψ ∘ α e = ψ → ∀ c ∈ F, c ∘ α e ∈ F) → F = TwistedCoboundaries ψ ∨ F = ContinuousTwistedCocycles ψ
variable (p) in
def ActsThroughProP : Prop := ∀ O : OpenSubgroup E, α.ker ≤ O.toSubgroup → ∃ k, O.toSubgroup.index = p ^ k
def PreservesDisc (G : OpenSubgroup E) {U : OpenSubgroup Q} {h : ℕ} (τ : U.toSubgroup →* Multiplicative (Fin h → ℤ_[p])) : Prop := Continuous τ ∧ Function.Surjective τ ∧ ActsThroughProP p (α.comp G.toSubgroup.subtype) ∧
  ∀ e ∈ G, ∀ y : U.toSubgroup, ∃ z : U.toSubgroup, z = α e y ∧ (τ y = 1 → τ z = 1)
def HasNoStableSaturatedModule {W : GermWeightData p E} (X : Fd p W) : Prop := ∀ F, K.IsSaturatedBetween X.ρ X.d F → (∀ e, ∀ w ∈ F, (X.J e).1 *ᵥ (X.σ e ∘ w) ∈ F) → (∀ w ∈ F, K.wg X.ρ w = 0) ∨ ∀ w, X.d ⬝ᵥ w = 0 → w ∈ F
end
def NormalSubgroupSimpleOrScalar : Prop := D.ForallLayerChainData fun p _ G _ _ _ X => ∀ N : Subgroup G, N.Normal → N ≤ X.g.ker → (2 * X.U.g - 2) ^ 2 < 2 * (X.h - 2) ^ 2 → HasNoStableSaturatedModule X → VirtuallySolubleAction.HoldsOffFinitelyManyWalls X.τ.ker 1 (IsSimpleUnder (p := p) X.α N) ∨
  ∀ ψ ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p X.U.Q, X.τ.ker ≤ ψ.ker → ψ ≠ 1 → ∀ e ∈ N, ∃ a : ℂ_[p], ∀ c ∈ ContinuousTwistedCocycles ψ, c ∘ X.α e - a • c ∈ TwistedCoboundaries ψ
def PowersToOpenSubgroups : Prop := SO.ForallSurfaceGroups fun p _ Y => ∃ m ≠ 0, ∀ (G : Type) [Group G] [TopologicalSpace G] [MeasureValuedCocycles.Pf G] (α : G →* MulAut Y.Q), (Continuous fun z : G × Y.Q => α z.1 z.2) → ActsThroughProP p α → ∀ ψ ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p Y.Q,
  IsSimpleUnder α ((· ^ m) '' {e | ψ ∘ α e = ψ}) ψ → ∀ O : OpenSubgroup G, IsSimpleUnder α O ψ
def ForAllDiscFamilies (T : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] (W : GermWeightData p G), Fd p W → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [MeasureValuedCocycles.Pf G] W (X : Fd p W), Kw p X.α → ActsThroughProP p X.α → T p G W X
def SimpleAtGeneralPoints : Prop := ForAllDiscFamilies fun p _ G _ _ _ X => 13 ≤ X.h → (2 * X.U.g - 2) ^ 2 < 2 * (X.h - 2) ^ 2 → HasNoStableSaturatedModule X → VirtuallySolubleAction.HoldsOffFinitelyManyWalls X.τ.ker 1 fun ψ => ∀ O : OpenSubgroup G, IsSimpleUnder (p := p) X.α O ψ
def W6 : Prop := D.ForallLayerChainData fun _ _ _ _ _ _ X => 2 * X.U.g ≤ X.h + 1 → HasNoStableSaturatedModule X
def LayerFrames : Prop := ForAllAutomorphismActions fun p _ Y E _ _ α => (∃ G : OpenSubgroup E, ActsThroughProP p (α.comp G.toSubgroup.subtype) ∧ MulAut.conj.range.comap α ≤ G.toSubgroup) ∧ ∀ (G : OpenSubgroup E) (U : OpenSubgroup Y.Q) h τ, PreservesDisc (h := h) α G τ → 2 ≤ h →
  ∃ (W : GermWeightData p G.toSubgroup) (X : Fd p W) (φ : X.U.Q ≃ₜ* U.toSubgroup) (i : X.h = h), Kw p X.α ∧ ActsThroughProP p X.α ∧ X.U.g - 1 = U.toSubgroup.index * (Y.g - 1) ∧ (∀ y, (X.τ y).toAdd = (τ (φ y)).toAdd ∘ Fin.cast i ∧ ∀ e, (φ (X.α e y) : Y.Q) = α e (φ y)) ∧
    ∀ ψ : U.toSubgroup →* ℂ_[p], IsSimpleOnOpenSubgroups₂ α _ ψ ↔ ∀ O : OpenSubgroup G.toSubgroup, IsSimpleUnder X.α O (ψ.comp φ.toMulEquiv.toMonoidHom)
end ProPGrothendieck.MonodromyTensorLemmas.M
