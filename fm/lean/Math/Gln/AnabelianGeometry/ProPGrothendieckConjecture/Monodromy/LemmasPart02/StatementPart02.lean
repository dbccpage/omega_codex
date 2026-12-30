import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.InvariantTensors.Defs

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.D
open Module Filter AbsoluteGrothendieck.MultivariableSenOperator.Stmt ProPGrothendieck.CharacterVariety Multiplicative
open ProPGrothendieck.IR (ContinuousTwistedCocycles)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MonodromyTensorLemmas.K (IsSlotTensor ac PreservesLinesSemilinearly od lf)
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Classical Matrix
structure Fd (p : ℕ) [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] (W : GermWeightData p G) where
  U : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p
  h : ℕ
  α : G →* MulAut U.Q
  τ : U.Q →* Multiplicative (Fin h → ℤ_[p])
  χ : U.Q →* padicIntMvPowerSeries p h
  g : G →* (Fin h → ℤ_[p]) ≃ₗ[ℤ_[p]] Fin h → ℤ_[p]
  σ : G →* RingAut (padicIntMvPowerSeries p h)
  x : Fin U.g ⊕ Fin U.g → U.Q
  (ρ d : Fin U.g ⊕ Fin U.g → padicIntMvPowerSeries p h)
  J : G → GL (Fin U.g ⊕ Fin U.g) (padicIntMvPowerSeries p h)
  u : G → padicIntMvPowerSeries p h
  ok : (Continuous fun z : G × U.Q => α z.1 z.2) ∧ Continuous τ ∧ Function.Surjective τ ∧ (∀ y, χ y = th p (τ y).toAdd ∧ ∀ e, (τ (α e y)).toAdd = g e (τ y).toAdd) ∧ IsWeightOneDiscAction W g σ ∧ x = Sum.elim U.a U.b ∧ ρ = χ ∘ x - 1 ∧ d = ρ ᵥ* Matrix.J _ _ ∧
    (∀ e, PreservesLinesSemilinearly ρ d (σ e) (J e).1 1 (u e) ∧ ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (ev : padicIntMvPowerSeries p h →+* R), Continuous ev → ∀ c ∈ ContinuousTwistedCocycles ((ev.comp (σ e)).toMonoidHom.comp χ), c ∘ α e⁻¹ ∘ x = (J e).1.map ev *ᵥ (c ∘ x)) ∧
    ∀ (O : OpenSubgroup U.Q) (l : U.Q → ℂ_[p]) y, IsZeroExtendedHom O.toSubgroup l → (fun e => l (α e y)) ∈ W.C 1 ∧ (fun e => l (α e⁻¹ y)) ∈ W.C (-1)
section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] {W : GermWeightData p G} (X : Fd p W) {m : ℕ} (y : Fin m → Bool)
def Fd.A (e : G) := X.u e ^ (Finset.univ.filter (y · = false)).card • ac y (X.J e)
def wt : ℤ := ∑ j, bif y j then -1 else 1
abbrev Fd.φ : padicIntMvPowerSeries p X.h →+* MvPowerSeries (Fin X.h) ℂ_[p] := MvPowerSeries.map (zC p)
def Fd.a (i : Fin X.h) (l : Fin X.U.g ⊕ Fin X.U.g) : ℂ_[p] := zC p ((X.τ (X.x l)).toAdd i)
def Fd.LayerChainCondition : Prop := 2 ≤ X.h ∧ ∃ i j, X.a i ᵥ* Matrix.J _ _ ⬝ᵥ X.a j ≠ 0
end
def ForallLayerChainData (T : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] (W : GermWeightData p G), Fd p W → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] W X, T p G W X
def JetsAtOriginLemma : Prop := ForallPrimesAndRanks fun p _ h => ∀ (Y : Type) (δ : Y → padicIntMvPowerSeries p h) D ev (i : ℕ) φ, φ = MvPowerSeries.map (zC p) → CharacterVariety.IsInvariantDerivation D → IsPointOfLevel ev 0 → (HasOrderAlong δ D ⊥ ev i ↔ i ≤ od φ δ) ∧
  (i ≤ od φ δ → ∀ B, ¬ HasOrderAlong δ D B ev (i + 1) → ∃ ξ : Fin h → ℤ_[p], (∀ b ∈ B, ξ ⬝ᵥ b = 0) ∧ lf φ i (zC p ∘ ξ) ∘ δ ≠ 0)
def ConeFrameCocycles : Prop := ForallLayerChainData fun p _ _ _ _ _ X => (∀ T, K.ForAllNonisotropicChains T → X.LayerChainCondition → T ℂ_[p] _ _ _ X.φ (Matrix.J _ _) X.a X.ρ X.d) ∧ (∀ ψ : X.U.Q →* ℂ_[p], (∃ n : ℕ, ∀ y, (∀ i, (p : ℤ_[p]) ^ n ∣ (X.τ y).toAdd i) → ψ y = 1) ↔ ∃ ev, Tq ev ∧ ψ = ev.toMonoidHom.comp X.χ) ∧
  (∀ w, X.d ⬝ᵥ w = 0 ↔ ∃! c, c ∈ ContinuousTwistedCocycles X.χ ∧ c ∘ X.x = w) ∧ (∀ ev : Pt p X.h, Tq ev → (IsPointOfLevel ev 0 ↔ ev ∘ X.ρ = 0) ∧ ∀ w, (ev ∘ X.d) ⬝ᵥ w = 0 ↔ ∃! c, c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp X.χ) ∧ c ∘ X.x = w) ∧
  ∀ e e' w, X.d ⬝ᵥ w = 0 → (X.J 1).1 *ᵥ w = w ∧ (X.J (e * e')).1 *ᵥ (X.σ (e * e') ∘ w) = (X.J e).1 *ᵥ (X.σ e ∘ ((X.J e').1 *ᵥ (X.σ e' ∘ w)))
def SL : Prop := ForallLayerChainData fun _ _ _ _ _ W X => ∀ m (y : Fin m → Bool) δ D, X.LayerChainCondition → IsSlotTensor X.ρ X.d y δ → CharacterVariety.IsInvariantDerivation D → (∀ ev, Tq ev → Lw W (X.A y) δ D ev (wt y - (if IsPointOfLevel ev 0 then m else 0 : ℕ))) ∧
  X.A y 1 *ᵥ δ = δ ∧ ∀ e e', X.A y (e * e') *ᵥ (X.σ (e * e') ∘ δ) = X.A y e *ᵥ (X.σ e ∘ (X.A y e' *ᵥ (X.σ e' ∘ δ)))
def ZeroLocusAndDegreeAtOne : Prop := ForallLayerChainData fun p _ _ _ _ W X => ∀ m (y : Fin m → Bool) δ, X.LayerChainCondition → IsSlotTensor X.ρ X.d y δ → IsPrimitiveVector δ → (∀ e, ∃ a ≠ (0 : padicIntMvPowerSeries p X.h), ∃ b : padicIntMvPowerSeries p X.h, a • X.A y e *ᵥ (X.σ e ∘ δ) = b • δ) → od X.φ δ = m ∧ ∃ c, IsLineMultiplier X.σ (X.A y) δ c ∧
  (∀ ev, Tq ev → ev ∘ c ∈ W.C (wt y) ∧ (¬ IsPointOfLevel ev 0 → ev ∘ δ ≠ 0)) ∧ (∀ B ≠ ⊤, IsPSaturated B → (∀ e, ∀ b ∈ B, X.g e b ∈ B) → ∃ ξ : Fin X.h → ℤ_[p], (∀ b ∈ B, ξ ⬝ᵥ b = 0) ∧ lf X.φ m (zC p ∘ ξ) ∘ δ ≠ 0) ∧
  ∀ f ≠ 0, ∀ q ≠ 0, (∀ e, c e * X.σ e f * q = f * X.σ e q) → wt y + (X.φ f).order.toNat = (X.φ q).order.toNat
section
variable {R n : Type} [CommRing R] [Fintype n] {r : ℕ} (δ : (Fin r → n) → R)
def We (w : n → R) : Prop := ∀ s : Fin (r + 1) → n, ∑ j : Fin (r + 1), (-1) ^ j.1 * w (s j) * δ (s ∘ j.succAbove) = 0
def IsAlternatingDecomposableInKer (ρ d : n → R) : Prop := We δ ρ ∧ ∀ s, (∀ π : Equiv.Perm _, δ (s ∘ π) = π.sign • δ s) ∧ ∀ j w, w = (fun i => δ (Function.update s j i)) → d ⬝ᵥ w = 0 ∧ We δ w
variable (r) in
def tp (J : Matrix n n R) : Matrix (Fin r → n) (Fin r → n) R := .of fun s s' => ∏ j, J (s j) (s' j)
end
def StableModuleVectorLinearAtOne : Prop := ForallLayerChainData fun p _ _ _ _ W X => ∀ F, X.LayerChainCondition → K.IsSaturatedBetween X.ρ X.d F → (∀ e, ∀ w ∈ F, (X.J e).1 *ᵥ (X.σ e ∘ w) ∈ F) → ∃ (r : ℕ) (δ : (Fin (r + 1) → _) → _) (c : _), finrank (padicIntMvPowerSeries p X.h) F = r + 1 ∧ (∀ w, w ∈ F ↔ We δ w) ∧ IsPrimitiveVector δ ∧ IsAlternatingDecomposableInKer δ X.ρ X.d ∧ od X.φ δ = 1 ∧
  IsLineMultiplier X.σ (fun e => tp _ (X.J e).1) δ c ∧ (∀ ev, Tq ev → ev ∘ c ∈ W.C (-r) ∧ (¬ IsPointOfLevel ev 0 → ev ∘ δ ≠ 0)) ∧ (∀ (ξ : _ → ℂ_[p]) x, x = ∑ i, ξ i • X.a i → IsAlternatingDecomposableInKer (lf X.φ 1 ξ ∘ δ) x (x ᵥ* Matrix.J _ _)) ∧
  ∀ B ≠ ⊤, IsPSaturated B → (∀ e, ∀ b ∈ B, X.g e b ∈ B) → ∃ ξ : Fin X.h → ℤ_[p], (∀ b ∈ B, ξ ⬝ᵥ b = 0) ∧ lf X.φ 1 (zC p ∘ ξ) ∘ δ ≠ 0
def FramesExist₂ : Prop := ∀ (p h : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (W : GermWeightData p G) (U : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (α : G →* MulAut U.Q) (τ : U.Q →* Multiplicative (Fin h → ℤ_[p])), 2 ≤ h → (Continuous fun z : G × U.Q => α z.1 z.2) → Continuous τ → Function.Surjective τ →
  (∀ e y, τ y = 1 → τ (α e y) = 1) → (∀ (O : OpenSubgroup U.Q) (l : U.Q → ℂ_[p]) y, IsZeroExtendedHom O.toSubgroup l → (fun e => l (α e y)) ∈ W.C 1 ∧ (fun e => l (α e⁻¹ y)) ∈ W.C (-1)) → ∃ χ g σ x ρ d J u ok, (⟨U, h, α, τ, χ, g, σ, x, ρ, d, J, u, ok⟩ : Fd p W).h = h
def OfE : Prop := (GermWeightsAdditive → ConeFrameCocycles → SL) ∧ (K.ChainDegreesNonneg → MultiplierAtPoint → AbstractCountingTheorem → JetsAtOriginLemma → ConeFrameCocycles → SL → ZeroLocusAndDegreeAtOne) ∧ (GermWeightsAdditive → AbstractCountingTheorem → JetsAtOriginLemma → ConeFrameCocycles → StableModuleVectorLinearAtOne)
end ProPGrothendieck.MonodromyTensorLemmas.D
