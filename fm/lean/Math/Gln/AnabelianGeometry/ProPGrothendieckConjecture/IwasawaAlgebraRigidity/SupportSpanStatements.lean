import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.PlacesStatements

noncomputable section
namespace ProPGrothendieck.FreeQuotientUniqueCurveFinGen
open NumberField MulAction ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.NumberFieldCase₂ Module Filter
open scoped Pointwise
def SmallSupportLargeSpan : Prop := ∀ (G X : Type) [Group G] [Fintype X] (ρ : G →* Equiv.Perm X) (O : Set X) (P : Submodule ℚ (X → ℚ)), (∀ x y, ∃ g, ρ g x = y) → (∀ f ∈ P, ∀ x ∉ O, f x = 0) →
  Fintype.card X * finrank ℚ P ≤ O.ncard * finrank ℚ (gs ρ P)
def InvertingInvolutionBound : Prop := ∀ (G X : Type) [Group G] [Fintype X] (ρ : G →* Equiv.Perm X) (c : G) (t : Finset G) (T : Submodule ℚ (X → ℚ)), c * c = 1 → IsStableUnderSet ρ ⊤ T →
  (∀ u ∈ t, Odd (orderOf (ρ u)) ∧ ∃ g, ρ (g * c * g⁻¹) * ρ u * ρ (g * c * g⁻¹) = (ρ u)⁻¹) → finrank ℚ T ≤ fx ρ t T + 2 * t.card * fx ρ {c} T
def ForallFreeProPSubgroupPairs (T : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω], Fr p Ω → (H V₀ : Subgroup (RatGaloisGroup Ω)) → Prop) : Prop := ForallWeightData fun p _ Ω _ _ Φ => ∀ H V₀ : Subgroup (RatGaloisGroup Ω), IsClosed (H : Set (RatGaloisGroup Ω)) → H ≤ V₀ →
  IsOpen (V₀ : Set (RatGaloisGroup Ω)) → T p Ω Φ H V₀
def R1 : Prop := ForallFreeProPSubgroupPairs fun _ _ Ω _ _ Φ H V₀ => (∀ l ∈ V₀, ∀ x ∈ H, l * x * l⁻¹ ∈ H) → (∀ g : RatGaloisGroup Ω, (stabilizer _ (g • Φ.w) ⊓ V₀ ⊔ H).index = 0) → ∀ k, ∃ V, H ≤ V ∧ V ≤ V₀ ∧ IsOpen (V : Set (RatGaloisGroup Ω)) ∧
  ∀ x : RatGaloisGroup Ω ⧸ V, k * (orbit Φ.D x).ncard ≤ V.index
def UnitRootLayer (p : ℕ) {Ω : Type} [Field Ω] [Algebra ℚ Ω] (V₀ : Subgroup (RatGaloisGroup Ω)) (n : ℕ) : Subgroup (RatGaloisGroup Ω) := V₀ ⊓ ⨅ (y : (𝓞 Ω)ˣ) (_ : ∀ x ∈ V₀, x • y.1 ^ p ^ n = y.1 ^ p ^ n), stabilizer _ y.1
def R2 : Prop := ForallFreeProPSubgroupPairs fun p _ Ω _ _ Φ _ V₀ => ∀ h, (∀ x : RatGaloisGroup Ω ⧸ V₀, (orbit Φ.D x).ncard ≤ h) → ∃ c, ∀ n, IsOpen (UnitRootLayer p V₀ n : Set (RatGaloisGroup Ω)) ∧ ∀ x : RatGaloisGroup Ω ⧸ UnitRootLayer p V₀ n, (orbit Φ.D x).ncard ≤ c * p ^ (n * (h + 1))
def R3 : Prop := ForallFreeProPSubgroupPairs fun p _ Ω _ _ Φ _ V₀ => ∃ (c : ℕ) (t : Finset (RatGaloisGroup Ω)), (∀ u ∈ t, cy p ℚ Ω u = 1) ∧ ∀ n, (∀ u ∈ t, (∃ k, qt (UnitRootLayer p V₀ n) u ^ p ^ k = 1) ∧ ∃ g, g * Φ.c * g⁻¹ * u * (g * Φ.c * g⁻¹) = u⁻¹) ∧
  ∀ x : RatGaloisGroup Ω ⧸ UnitRootLayer p V₀ n, p ^ (n * (V₀.index / 2 - 1)) ≤ c * (orbit (Subgroup.closure (t : Set (RatGaloisGroup Ω))) x).ncard
def R4 : Prop := ForallPermutationRep fun p _ Ω X _ _ _ Φ ρ => KummerCharacters₂.LogarithmMatrixZeroBlockBound p → ∀ (O : Set X) (t : Finset (RatGaloisGroup Ω)) (A : Submodule ℚ (X → ℚ)) (b : ℕ), (∀ x y, ∃ g, ρ g x = y) → (∀ d ∈ Φ.D, ρ d '' O = O) → (∀ f, f ∈ A ↔ ∀ x ∉ O, f x = 0) →
  (∀ u ∈ t, cy p ℚ Ω u = 1 ∧ Odd (orderOf (ρ u)) ∧ ∃ g, g * Φ.c * g⁻¹ * u * (g * Φ.c * g⁻¹) = u⁻¹) → b * fx ρ t (⊤ : Submodule ℚ (X → ℚ)) ≤ Fintype.card X →
  4 * (t.card + 1) * p * O.ncard ^ 2 ≤ b → ∀ᶠ r in atTop, ∀ E ∈ ({Φ.C (tw p ρ r), Φ.UnitLogarithmSpan (tw p ρ r)} : Set _), E ⊓ bc (nw r A) = ⊥
def SupportSpanImplications : Prop := (SmallSupportLargeSpan → InvertingInvolutionBound → R4) ∧ (R1 → R2 → R3 → R4 → TwoPlacesAreSmall)
end ProPGrothendieck.FreeQuotientUniqueCurveFinGen
