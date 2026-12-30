import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CharacterVarieties.TorsionPointDefs

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.D
open Module Filter AbsoluteGrothendieck.MultivariableSenOperator.Stmt ProPGrothendieck.CharacterVariety
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Classical Matrix
section
variable (p : ℕ) [Fact p.Prime] (h : ℕ)
abbrev Pt : Type := padicIntMvPowerSeries p h →+* ℂ_[p]
abbrev FlatType₂ : Type := Submodule ℤ_[p] (Fin h → ℤ_[p]) × Pt p h
variable {p h}
def IsOfOrderOnPoints (k : ℕ) (e : Pt p h → ℂ_[p]) : Prop := ∃ c : ℝ, ∀ n : ℕ, ∃ a : (Fin h → ℤ_[p]) →₀ ℂ_[p], (∀ y, ‖a y‖ ≤ c * p ^ (k * n)) ∧ ∀ ev, IsPointOfLevel ev n → e ev = a.sum fun y z => z * ev (th p y)
def IsDenseInFlat (Z : Set (Pt p h)) (w : FlatType₂ p h) : Prop := IsPSaturated w.1 ∧ Tq w.2 ∧ ∀ S : Finset _, (∀ a ∈ S, a ∉ w.1) → ∃ ev ∈ Z, IsTorsionPointOnFlat w.2 w.1 ev ∧ ∀ a ∈ S, ev (th p a) ≠ 1
variable {Y : Type} (δ : Y → padicIntMvPowerSeries p h)
def IsPrimitiveVector : Prop := ∀ P, (∀ y, P ∣ δ y) → IsUnit P
def HasOrderAlong (D : CharacterVariety.DerivationFamily p h) (B : Submodule ℤ_[p] (Fin h → ℤ_[p])) (ev : Pt p h) (i : ℕ) : Prop := ∀ (l : List _) y, (∀ x ∈ l, B ≤ LinearMap.ker x) → l.length < i → ev (l.foldr (D ·) (δ y)) = 0
end
def VanishingOrderOperations : Prop := ForallPrimesAndRanks fun p _ h => ∀ k (e : Pt p h → ℂ_[p]), ((∃ c : ℝ, ∀ n : ℕ, ∃ F : padicIntMvPowerSeries p h →₀ ℂ_[p], (∀ f, ‖F f‖ ≤ c * p ^ (k * n)) ∧ ∀ ev, IsPointOfLevel ev n → e ev = F.sum fun f z => z * ev f) → IsOfOrderOnPoints k e) ∧ (IsOfOrderOnPoints k e → (∀ k' e', IsOfOrderOnPoints k' e' → IsOfOrderOnPoints (k + k') (e * e') ∧ (k' ≤ k → IsOfOrderOnPoints k (e + e'))) ∧
  (∃ c : ℝ, ∀ n, ‖∑ᶠ ev ∈ {ev | IsPointOfLevel ev n}, e ev‖ * p ^ (h * n) ≤ c * p ^ (k * n)) ∧ ∀ h' (L : _ →ₗ[ℤ_[p]] Fin h' → ℤ_[p]) (π : padicIntMvPowerSeries p h →+* padicIntMvPowerSeries p h'), Continuous π → (∀ a, π (th p a) = th p (L a)) → IsOfOrderOnPoints k fun ev => e (ev.comp π))
def VanishingOrderProperty : Prop := ForallPrimesAndRanks fun p _ h => ∀ k (e : Pt p h → ℂ_[p]) (S : Finset (FlatType₂ p h)) ev, IsOfOrderOnPoints k e → (∀ v, Tq v → e v ≠ 0 → ∃ w ∈ S, IsTorsionPointOnFlat w.2 w.1 v) → Tq ev → (∀ w ∈ S, IsTorsionPointOnFlat w.2 w.1 ev → k < finrank ℤ_[p] w.1) → e ev = 0
def FlatsOfSet : Prop := ForallPrimesAndRanks fun p _ h => ∀ Z : Set (Pt p h), ∃ S : Finset (FlatType₂ p h), (∀ ev ∈ Z, Tq ev → ∃ w ∈ S, IsTorsionPointOnFlat w.2 w.1 ev) ∧ (∀ w, IsDenseInFlat Z w → ∃ u ∈ S, u.1 ≤ w.1 ∧ IsTorsionPointOnFlat u.2 u.1 w.2) ∧ ∀ w ∈ S, IsDenseInFlat Z w ∧ ∀ u, IsDenseInFlat Z u → u.1 ≤ w.1 → IsTorsionPointOnFlat u.2 u.1 w.2 → u.1 = w.1
def PointsOfFlatLemma : Prop := ForallPrimesAndRanks fun p _ h => (∀ n, {ev : Pt p h | IsPointOfLevel ev n}.ncard = p ^ (h * n)) ∧ ∀ w : FlatType₂ p h, ∃ c, ∀ n, {ev | IsPointOfLevel ev n ∧ IsTorsionPointOnFlat w.2 w.1 ev}.ncard * p ^ (finrank ℤ_[p] w.1 * n) ≤ c * p ^ (h * n)
def BoundedOrderPrimitiveZeros : Prop := ForallPrimesAndRanks fun p _ h => ∀ (Y : Type) (δ : Y → padicIntMvPowerSeries p h) D, CharacterVariety.IsInvariantDerivation D → (δ ≠ 0 → ∃ d, ∀ ev, Tq ev → ¬ HasOrderAlong δ D ⊥ ev d) ∧ ∀ w, IsDenseInFlat {ev | ev ∘ δ = 0} w → (∀ ev, IsTorsionPointOnFlat w.2 w.1 ev → ev ∘ δ = 0) ∧ (IsPrimitiveVector δ → 2 ≤ finrank ℤ_[p] w.1)
def PadicDiscLemma : Prop := ForallPrimesAndRanks fun p _ h => ∀ (u : padicIntMvPowerSeries p h) lg, IsUnit u → MeasureValuedCocycles.IsPadicLogOnNormOne lg → IsOfOrderOnPoints 1 fun ev => lg (ev u)
structure GermWeightData (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] where
  C : ℤ → Submodule ℂ_[p] (G → ℂ_[p])
  ok : 1 ∈ C 0 ∧ (∀ v w, ∀ f ∈ C v, (∀ f' ∈ C w, f * f' ∈ C (v + w)) ∧ ∀ f', f =ᶠ[nhds 1] f' → f' ∈ C v) ∧ ∃ lg s, ∃ la ≠ (0 : ℂ_[p]), MeasureValuedCocycles.IsPadicLogOnNormOne lg ∧ ∀ (w : ℤ) (θ : G →* ℂ_[p]), ⇑θ ∈ C w → lg (θ s) = w * la
section
variable {p : ℕ} [Fact p.Prime] {h : ℕ} {G Y : Type} [Group G] [TopologicalSpace G] [Fintype Y] (W : GermWeightData p G) (g : G →* (Fin h → ℤ_[p]) ≃ₗ[ℤ_[p]] Fin h → ℤ_[p]) (σ : G →* RingAut (padicIntMvPowerSeries p h)) (A : G → Matrix Y Y (padicIntMvPowerSeries p h)) (δ : Y → padicIntMvPowerSeries p h)
def IsWeightOneDiscAction : Prop := ∀ a, Continuous (g · a) ∧ (∀ i, (fun e => zC p (g e a i)) ∈ W.C 1) ∧ ∀ e, Continuous (σ e) ∧ σ e (th p a) = th p (g e a)
def IsLineMultiplier (c : G → padicIntMvPowerSeries p h) : Prop := c 1 = 1 ∧ ∀ e, A e *ᵥ (σ e ∘ δ) = c e • δ ∧ ∀ e', c (e * e') = c e * σ e (c e')
def Lw (D : CharacterVariety.DerivationFamily p h) (ev : Pt p h) (w : ℤ) : Prop := ∀ B (l : List _) y, (∀ x ∈ l, B ≤ LinearMap.ker x) → HasOrderAlong δ D B ev l.length → (fun e => ∑ z, ev (A e y z * l.foldr (D ·) (δ z))) ∈ W.C w
end
def ForallDiscActions (T : ∀ (p : ℕ) [Fact p.Prime] (h : ℕ) (G : Type) [Group G] [TopologicalSpace G], GermWeightData p G → (G →* (Fin h → ℤ_[p]) ≃ₗ[ℤ_[p]] Fin h → ℤ_[p]) → (G →* RingAut (padicIntMvPowerSeries p h)) → CharacterVariety.DerivationFamily p h → Prop) : Prop := ForallPrimesAndRanks fun p _ h =>
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (W : GermWeightData p G) g σ D, IsWeightOneDiscAction W g σ → CharacterVariety.IsInvariantDerivation D → T p h G W g σ D
def StableSetFlatsStable : Prop := ForallDiscActions fun p _ h G _ _ _ g σ _ => ∀ (Z : Set (Pt p h)) w, (∀ e, ∀ ev ∈ Z, ev.comp (σ e) ∈ Z) → IsDenseInFlat Z w → (∀ u, IsDenseInFlat Z u → u.1 ≤ w.1 → IsTorsionPointOnFlat u.2 u.1 w.2 → u.1 = w.1) → ∃ O : OpenSubgroup G, ∀ e ∈ O, w.2.comp (σ e) = w.2 ∧ ∀ b ∈ w.1, g e b ∈ w.1
def MultiplierAtPoint : Prop := ForallDiscActions fun p _ h _ _ _ W g σ D => ∀ (Y : Type) [Fintype Y] A (δ : Y → _) c B (ev : Pt p h) (i : ℕ) w, IsLineMultiplier σ A δ c → IsPSaturated B → (∀ e, ∀ b ∈ B, g e b ∈ B) → Tq ev → Lw W A δ D ev w → HasOrderAlong δ D B ev i → ¬ HasOrderAlong δ D B ev (i + 1) → ev ∘ c ∈ W.C (w + i)
def AbstractCountingTheorem : Prop := ForallDiscActions fun p _ h _ _ _ W g σ D => ∀ (Y : Type) [Fintype Y] A (δ : Y → _) c (w : ℤ) (k : ℕ) (j : Pt p h → ℕ), 2 ≤ h → IsLineMultiplier σ A δ c → IsPrimitiveVector δ → (∀ ev, j ev = if IsPointOfLevel ev 0 then k else 0) → (∀ ev, Tq ev → Lw W A δ D ev (w - j ev) ∧ HasOrderAlong δ D ⊥ ev (j ev)) →
  ∀ ev, Tq ev → ev ∘ c ∈ W.C w ∧ ¬ HasOrderAlong δ D ⊥ ev (j ev + 1) ∧ (IsPointOfLevel ev 0 → ∀ B ≠ ⊤, IsPSaturated B → (∀ e, ∀ b ∈ B, g e b ∈ B) → ¬ HasOrderAlong δ D B ev (k + 1))
def GermWeightsAdditive : Prop := ForallDiscActions fun p _ _ G _ _ W _ _ _ => ∀ (S : Type) [Fintype S] m (A : Fin m → G → Matrix S S ℂ_[p]) (w : Fin m → ℤ) (f : (Fin m → S) → ℂ_[p]) (V : Fin m → Submodule ℂ_[p] (S → ℂ_[p])),
  (∀ j, (∀ v ∈ V j, ∀ s, (fun e => (A j e *ᵥ v) s) ∈ W.C (w j)) ∧ ∀ y, (fun s => f (Function.update y j s)) ∈ V j) → ∀ y : Fin m → S, (fun e => ∑ z : Fin m → S, (∏ j, A j e (y j) (z j)) * f z) ∈ W.C (∑ j, w j)
def OfD : Prop := (VanishingOrderOperations → VanishingOrderProperty) ∧ (FlatsOfSet → StableSetFlatsStable) ∧ (VanishingOrderOperations → PadicDiscLemma) ∧ (VanishingOrderOperations → FlatsOfSet → PointsOfFlatLemma → BoundedOrderPrimitiveZeros → PadicDiscLemma → MultiplierAtPoint → AbstractCountingTheorem)
end ProPGrothendieck.MonodromyTensorLemmas.D
