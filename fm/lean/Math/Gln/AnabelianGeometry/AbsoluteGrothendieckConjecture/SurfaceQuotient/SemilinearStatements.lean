import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DegreeTwoStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.IdealsAndModules

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {G : Type} [Group G] {S : Type} [CommRing S]
def Cro (W : Subgroup G) (θ : G →* (S ≃+* S)) (κ : W →* Sˣ) : Prop :=
  W.Normal ∧ (∀ w ∈ W, θ w = 1) ∧
    ∀ (y : G) (w w' : W), (w' : G) = y * w * y⁻¹ → θ y (κ w : S) = (κ w' : S)
def IsSemilinearAction₂ (W : Subgroup G) (θ : G →* (S ≃+* S)) (κ : W →* Sˣ) {M : Type} [AddCommGroup M] [Module S M]
    (τ : G →* AddMonoid.End M) : Prop :=
  (∀ (y : G) (a : S) (m : M), τ y (a • m) = θ y a • τ y m) ∧ ∀ (w : W) (m : M), τ w m = (κ w : S) • m
def DvR (W : Subgroup G) (θ : G →* (S ≃+* S)) (κ : W →* Sˣ) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module S M] [Module.Finite S M] (τ : G →* AddMonoid.End M), IsSemilinearAction₂ W θ κ τ →
    W.index ∣ Module.finrank S M
def DvP (W : Subgroup G) (θ : G →* (S ≃+* S)) (κ : W →* Sˣ) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module S M] [Module.Finite S M] (τ : G →* AddMonoid.End M), IsSemilinearAction₂ W θ κ τ →
    (∀ m : M, (p : S) • m = 0) → (∃ m : M, ∀ a : S, a • m = 0 → (p : S) ∣ a) →
    ∃ m : Fin W.index → M, ∀ c : Fin W.index → S, ∑ i : Fin W.index, c i • m i = 0 → ∀ i : Fin W.index, (p : S) ∣ c i
end

def Div_Cut : Prop := ∀ (G : Type) [Group G] (S : Type) [CommRing S] [IsDomain S] [IsLocalRing S]
    [IsNoetherianRing S] (W Z : Subgroup G) (θ : G →* (S ≃+* S)) (κ : W →* Sˣ) (xs : List S),
    Cro W θ κ → Z.Normal → Z ≤ W → (∃ k : ℕ, Z.index = p ^ k) → IndexPCharacterChain p Z ⊤ W →
    RingTheory.Sequence.IsRegular S xs → Ideal.ofList xs = IsLocalRing.maximalIdeal S →
    Ideal.span ({(p : S)} ∪ {a : S | ∃ w : W, a = (κ w : S) - 1}) = IsLocalRing.maximalIdeal S →
    Nat.card (S ⧸ IsLocalRing.maximalIdeal S) = p →
    Nat.card (S ⧸ Ideal.span ({(p : S)} ∪ {a : S | ∃ w : W, (w : G) ∈ Z ∧ a = (κ w : S) - 1})) =
      p ^ Z.relIndex W → DvR W θ κ

def SemilinearDivisibilityOverGroupRing : Prop := Div_Cut p → ∀ (G : Type) [Group G] (h : ℕ) (W Z : Subgroup G)
    (θ : G →* (padicIntMvPowerSeries p h ≃+* padicIntMvPowerSeries p h)) (κ : W →* (padicIntMvPowerSeries p h)ˣ) (ab : W →* Multiplicative (Fin h → ℤ_[p])),
    Cro W θ κ → Function.Surjective ab → (∀ w : W, (κ w : padicIntMvPowerSeries p h) = th p (ab w).toAdd) → Z ≤ W → Z.Normal →
    (∀ w : W, (w : G) ∈ Z ↔ ∀ j : Fin h, (p : ℤ_[p]) ∣ (ab w).toAdd j) → IndexPCharacterChain p Z ⊤ W →
    DvR W θ κ ∧ DvP p W θ κ

def Exp_Cut : Prop := ∀ (G : Type) [Group G] (S : Type) [CommRing S] [IsDomain S] [IsNoetherianRing S]
    (W : Subgroup G) (θ : G →* (S ≃+* S)) (κ : W →* Sˣ) (ι : S ≃+* S) (J : Type) [AddCommGroup J] [Module S J]
    [Module.Finite S J] (τ : G →* AddMonoid.End J) (b : J → J → S) (n : ℕ) (y : Fin n → J) (v c : ℕ) (u : S),
    Prime (p : S) → Cro W θ κ → W.index ≠ 0 → DvP p W θ κ → IsSemilinearAction₂ W θ κ τ →
    (∀ (a : S) (z : J), a • z = 0 → a = 0 ∨ z = 0) → (∀ (g : G) (a : S), θ g (ι a) = ι (θ g a)) →
    (∀ w : W, ι (κ w : S) = ((κ w)⁻¹ : Sˣ)) →
    (∀ (a : S) (z z' w : J), b (a • z + z') w = a * b z w + b z' w) →
    (∀ (a : S) (z w w' : J), b z (a • w + w') = ι a * b z w + b z w') →
    (∀ (g : G) (z w : J), b (τ g z) (τ g w) = θ g (b z w)) →
    (∀ z : J, ∃ a : S, a ≠ 0 ∧ a • z ∈ Submodule.span S (Set.range y)) →
    (Matrix.of fun i j : Fin n => b (y i) (y j)).det = (p : S) ^ v * u → ¬ (p : S) ∣ u → v ≤ c * W.index →
    ∀ l : J → S, (∀ (a : S) (w w' : J), l (a • w + w') = ι a * l w + l w') →
      ∃ (a : S) (z : J), ¬ (p : S) ∣ a ∧ ∀ w : J, (p : S) ^ c * a * l w = b z w

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
