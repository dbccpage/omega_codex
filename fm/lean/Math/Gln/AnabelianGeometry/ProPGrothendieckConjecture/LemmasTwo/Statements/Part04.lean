import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Module Filter Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] (X : Mx (cy p K Ω) g n P E) {O : Subgroup P} (ψ : O →* ℂ_[p]) (θ : ℂ_[p])
def ClassesVanishingOn₂ (A : Set P) : Submodule ℚ_[p] (ψ.ker → ℂ_[p]) := .span _ {l | (∀ y, l y ∈ ℚ_[p]⟮θ⟯) ∧ ∃ f ∈ VanishingCrossedHoms X ψ A, l = f ∘ (↑)}
variable {ψ}
def NoTripleEquivariantMap (Z : S.BoundedHomSpace₂ p) (V : Submodule ℚ_[p] (ψ.ker → ℂ_[p])) (G : Set (padicAbsGaloisGroup p × E × ℂ_[p])) : Prop := ∀ d : End ℚ_[p] V, (∀ l, θ • (d l).1 = l.1) →
  S.NoPairEquivariantMap {a | ∃ z ∈ G, a.1 = Z.t z.1 ∧ ∀ (l : V) (x y : ψ.ker), ActionSendsTo X z.2.1 x.1 y.1 → (a.2 l).1 y = z.2.2 * l.1 x} d
end
def K1 : Prop := ForallLocalTripods fun p _ _ _ _ _ P E _ _ _ _ _ _ _ X ι Y => LocalExtensionCondition X → ∀ (F : Type) [Field F] [Algebra (Qb p) F] [IsAlgClosed F] (u : F) r, IsTripodField Y u r → ∀ O : Subgroup P, IsOpen (O : Set P) → Set.range Y.i ⊆ O → ∀ᶠ σ in 𝓝 1, ∀ e,
  (e, σ) ∈ PairsOverPlace X.π.toMonoidHom ι → ActionSetCondition X e (Set.range Y.i) → (∀ c, ‖c‖ ≤ 1 → ‖σ c - c‖ < 1) → (∀ m w, w ^ p ^ m = 1 → σ w = w) → ∃ (κ : ℚ_[p] → ℤ_[p]) (α β : ℤ_[p]), ContinuousAt κ 1 ∧ (∀ x ≠ 0, ∀ y ≠ 0, κ (x * y) = κ x + κ y) ∧
    (∀ (m : ℕ) (w : Qb p) (c : ℚ), w ^ p ^ m = c → σ w ≠ w → κ c ≠ 0) ∧ ∀ U : ℕ → OpenSubgroup E, (∀ m, e ∈ U m ∧ ∀ d, X.j (Y.i d) ∈ U m) → ∃ 𝓕 : ℕ → Filter (S.BoundedHomSpace₂ p), (∀ m, (𝓕 m).NeBot ∧ ∀ W ∈ 𝓝 1, ∀ᶠ Z in 𝓕 m, Z.H ⊆ W) ∧
      ∀ a b : ℤ, ¬ (p : ℤ) ∣ a → b ≠ 0 → a + b ≠ 0 → ∀ᶠ m in atTop, ∀ (θ : ℂ_[p]) (ψ : O →* ℂ_[p]) (A : Set P), IsPrimitiveRoot θ (p ^ (m + 1)) → IsLocallyConstant ψ → ψ ^ p ^ (m + 1) = 1 →
        (∀ y : O, (y = Y.i (Y.c 0) → ψ y = θ ^ a) ∧ (y = Y.i (Y.c 1) → ψ y = θ ^ b)) → (∀ s ∈ U m, ActionSetCondition X s O ∧ ∀ x y : O, ActionSendsTo X s x y → ψ y = ψ x) → VanishingCrossedHoms X ψ (Set.range Y.i ∪ A) ⊆ VanishingCrossedHoms X ψ O →
        (∀ z ∈ PairsOverPlace X.π.toMonoidHom ι, z.1 ∈ U m → ActionSetCondition X z.1 (Set.range Y.i) → ∀ f ∈ VanishingCrossedHoms X ψ A, ∃ μ, IsEigenclass₂ X ψ f z.1 μ) → ∃ N ∈ 𝓝 (1 : E), ∀ᶠ Z in 𝓕 m,
          NoTripleEquivariantMap X θ Z (ClassesVanishingOn₂ X ψ θ (Set.range Y.i)) (insert (σ ^ 2, e ^ 2, θ ^ (2 * (a * κ (a / (a + b)) + b * κ (b / (a + b)) + a * α + b * β)).appr (m + 1))
            {z | z.1 ∈ Z.H ∧ z.2.1 ∈ N ∧ (z.2.1, z.1) ∈ PairsOverPlace X.π.toMonoidHom ι ∧ ActionSetCondition X z.2.1 (Set.range Y.i) ∧ z.2.2 = 1}) → ActsAsFieldMapsNearOne ψ Y A r
def OfK : Prop := (S.LC → S.TT → MotivesForAllParts → K1) ∧ (ShrinkingClaim → S.FewTwistsHaveMap → S.TwoPieceStatement → TwistInjectiveOnLines → K1 → LinePreservedNearOne)
end ProPGrothendieck.MotivicMarkedExtensions.G
