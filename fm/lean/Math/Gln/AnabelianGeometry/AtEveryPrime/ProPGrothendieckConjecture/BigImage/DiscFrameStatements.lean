import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.DiscFrameStatements
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart02.StatementPart02


noncomputable section

namespace ProPGrothendieck.BigImage₂
open Matrix Multiplicative AbsoluteGrothendieck.MultivariableSenOperator.Stmt ProPGrothendieck.CharacterVariety ProPGrothendieck.MonodromyTensorLemmas ProPGrothendieck.MonodromyTensorLemmas.D
open ProPGrothendieck.MonodromyTensorLemmas.K (IsSlotTensor WedgePureTensorSpan tn)
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Kronecker Classical

def ForAllWeightedActionsAtEveryPrime (T : ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroupAtEveryPrime p) (G : Type) [Group G] [TopologicalSpace G], (G →* MulAut Y.Q) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroupAtEveryPrime p) (G : Type) [Group G] [TopologicalSpace G] [MeasureValuedCocycles.Pf G] (α : G →* MulAut Y.Q),
  (Continuous fun z : G × Y.Q => α z.1 z.2) → MonodromyTensorLemmas.Kw p α → 7 ≤ Y.g → T p Y G α

def NoLineKeepsTracesUnderWeightsAtEveryPrime : Prop := ForAllWeightedActionsAtEveryPrime fun p _ _ _ _ _ α => NoLineKeepsTraces p α

def ExistsFrameOfWholeDiscAtEveryPrime : Prop := ForAllWeightedActionsAtEveryPrime fun p _ Y G _ _ α => ∃ (W : GermWeightData p G) (τ χ g σ x ρ d J u ok : _) (X : FdAtEveryPrime p W), X = ⟨Y, 2 * Y.g, α, τ, χ, g, σ, x, ρ, d, J, u, ok⟩ ∧ ↑τ.ker = KernelOfAllForms p Y.Q ∧ (∀ ψ ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p Y.Q, τ.ker ≤ ψ.ker) ∧ (∀ N, ActsByTorelliElements p α N ↔ N ≤ g.ker) ∧
  ∀ l : Y.Q →* Multiplicative ℤ_[p], Continuous l → ∃ ξ, ∀ y, (l y).toAdd = ξ ⬝ᵥ (τ y).toAdd

def MatricesAtTorsionPointAtEveryPrime : Prop := D.ForallLayerChainDataAtEveryPrime fun p _ G _ _ _ X => ∀ (N : Subgroup G) r (c : Fin r → _) i j (ev : Pt p X.h), N ≤ X.g.ker → IsComplementIndexing c i j → Tq ev → ev (X.ρ i * X.d j) ≠ 0 → ∃ ρ : N →* Matrix (Fin r) (Fin r) ℂ_[p], Continuous ρ ∧ IsTwistedCohomologyAction X.α (ev.toMonoidHom.comp X.χ) ρ ∧
  (∀ n : N, ev (X.ρ i * X.d j) • ρ n = (subquotientMatrix X.ρ X.d c i j (X.J n).1).map ev) ∧ ∀ r' (ρ' : N →* Matrix (Fin r') (Fin r') ℂ_[p]), IsTwistedCohomologyAction X.α (ev.toMonoidHom.comp X.χ) ρ' → (HasBigAdjointSpan (Set.range ρ) → HasBigAdjointSpan (Set.range ρ')) ∧ (Submodule.span ℂ_[p] (Set.range ρ') = ⊤ → Submodule.span ℂ_[p] (Set.range ρ) = ⊤)

def SimpleUnderOpenSubgroupsAtEveryPrime : Prop := ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [MeasureValuedCocycles.Pf G] (W : GermWeightData p G) (X : FdAtEveryPrime p W), Kw p X.α → 7 ≤ X.U.g → X.h = 2 * X.U.g → VirtuallySolubleAction.HoldsOffFinitelyManyWalls X.τ.ker 1 fun ψ => ∀ O : OpenSubgroup G, M.IsSimpleUnder (p := p) X.α ↑(X.g.ker ⊓ O.toSubgroup) ψ

def IsSecondDiscWithSplitMapsAtEveryPrime {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] {W : GermWeightData p G} (X : FdAtEveryPrime p W) {k : ℕ} (g : G →* (Fin k → ℤ_[p]) ≃ₗ[ℤ_[p]] Fin k → ℤ_[p]) (σ : G →* RingAut (padicIntMvPowerSeries p k)) (π : Bool → padicIntMvPowerSeries p X.h →+* padicIntMvPowerSeries p k) : Prop := IsWeightOneDiscAction W g σ ∧ ∀ b,
  Continuous (π b) ∧ Function.Injective (π b) ∧ (∀ e f, π b (X.σ e f) = σ e (π b f)) ∧ ∃ (L : _ →ₗ[ℤ_[p]] _) (L' : _ →ₗ[ℤ_[p]] _), L' ∘ₗ L = .id ∧ ∀ a, π b (th p a) = th p (L a)

def ExistsSecondDiscWithSplitMapsAtEveryPrime : Prop := D.ForallLayerChainDataAtEveryPrime fun p _ _ _ _ _ X => ∀ B ≠ ⊤, IsPSaturated B → (∀ e, ∀ b ∈ B, X.g e b ∈ B) → ∃ (k : ℕ) (g σ π : _), IsSecondDiscWithSplitMapsAtEveryPrime X (k := k) g σ π ∧ (∀ b ∈ B, π true (th p b) = π false (th p b)) ∧ ∃ ev : Pt p k, Tq ev ∧ IsPointOfLevel (ev.comp (π false)) 0 ∧ ¬ IsPointOfLevel (ev.comp (π true)) 0

def ForAllDiscPairsAtEveryPrime (T : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] (W : GermWeightData p G) (X : FdAtEveryPrime p W) (k : ℕ), (G →* RingAut (padicIntMvPowerSeries p k)) → (Bool → padicIntMvPowerSeries p X.h →+* padicIntMvPowerSeries p k) → ∀ (Y : Type) [Fintype Y], (G → Matrix Y Y (padicIntMvPowerSeries p k)) → Submodule (padicIntMvPowerSeries p k) (Y → padicIntMvPowerSeries p k) → Prop) : Prop :=
  D.ForallLayerChainDataAtEveryPrime fun p _ G _ _ W X => ∀ k g σ π, X.h = 2 * X.U.g → IsSecondDiscWithSplitMapsAtEveryPrime X (k := k) g σ π → T p G W X k σ π _ (fun e => π false (X.u e) • tn ![((X.J e)⁻¹.1ᵀ ⊗ₖ (X.J e)⁻¹.1ᵀ).map (π false), ((X.J e).1 ⊗ₖ (X.J e).1).map (π true)]) (WedgePureTensorSpan ![π false ∘ X.d, π true ∘ X.ρ] ![π false ∘ X.ρ, π true ∘ X.d])

def ExistsIntertwinerTensorAtEveryPrime : Prop := ForAllDiscPairsAtEveryPrime fun p _ G _ _ _ X k σ π _ _ A S => ∀ (N : Subgroup G) r (c : Fin r → _) i j (b : G → _), N.Normal → N ≤ X.g.ker → IsComplementIndexing c i j → b = (fun n => subquotientMatrix X.ρ X.d c i j (X.J n).1) → (∃ ev : Pt p X.h, Submodule.span ℂ_[p] ((b · |>.map ev) '' N) = ⊤) →
  (∀ n ∈ N, π false (b n).trace * π true (X.ρ i * X.d j) = π true (b n).trace * π false (X.ρ i * X.d j)) → ∃ δ e, IsPrimitiveVector δ ∧ IsLineMultiplier σ A δ e ∧ ∃ q ≠ (0 : padicIntMvPowerSeries p k), q • δ ∈ S

def WeightsAndOrdersOfMixedSlotsAtEveryPrime : Prop := ForAllDiscPairsAtEveryPrime fun p _ _ _ _ W _ k _ π _ _ A S => ∀ δ D (ev : Pt p k), CharacterVariety.IsInvariantDerivation D → (∃ q ≠ (0 : padicIntMvPowerSeries p k), q • δ ∈ S) → Tq ev → Lw W A δ D ev (0 - (∑ b, if IsPointOfLevel (ev.comp (π b)) 0 then 1 else 0 : ℕ)) ∧ ((∃ b, IsPointOfLevel (ev.comp (π b)) 0) → HasOrderAlong δ D ⊥ ev 2)

end ProPGrothendieck.BigImage₂
