import Gln.AnabelianGeometry.PadicSection.IntermediateStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Count
open SectionsAndComplements.FunctionField₂ Filter Topology
open scoped Pointwise

section Representations
variable {G : Type} [Group G] {l r : ℕ} [Fact l.Prime]

def DimensionsDivisible (p : ℕ) (ρ : G →* Matrix (Fin r) (Fin r) ℚ_[l]) : Prop :=
  ∀ W : Submodule ℚ_[l] (Fin r → ℚ_[l]), (∀ g, ∀ w ∈ W, (ρ g).mulVec w ∈ W) →
    p ∣ Module.finrank ℚ_[l] W

def HasTameRelations (p : ℕ) (ρ : G →* Matrix (Fin r) (Fin r) ℚ_[l]) : Prop :=
  ∃ (I : Subgroup G) (φ : G) (q : ℕ), 1 < q ∧ (∀ g h : G, g * h * g⁻¹ * h⁻¹ ∈ I) ∧
    (∀ σ ∈ I, ∀ τ ∈ I, IsProElement p (ρ (σ * τ * σ⁻¹ * τ⁻¹))) ∧
    ∀ τ ∈ I, IsProElement p (ρ (φ * τ * φ⁻¹ * (τ ^ q)⁻¹))

end Representations

def MultiplicitiesDivisible (p l : ℕ) [Fact l.Prime] : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (r : ℕ)
    (ρ : G →* Matrix (Fin r) (Fin r) ℚ_[l]), Continuous ρ → HasTameRelations p ρ →
    DimensionsDivisible p ρ → ∀ᶠ δ in 𝓝 1, p ∣ (ρ δ).charpoly.rootMultiplicity 1

variable {p : ℕ} [Fact p.Prime] (X : Curve p)

def SplitsOver (Z : X.Cover) (T : Finset X.Ω) (y : X.Ω) : Prop :=
  ∀ v, X.IsPadic v → (∀ t ∈ T, t ∈ v) → ∀ σ ∈ (Z ⊔ X.geometric).fixingSubgroup, σ • v = v → σ y = y

def HasTwoDiscs : Prop :=
  ∀ Z z₀, X.IsEtale Z → Z ⊓ X.geometric = ⊥ → X.IsRational Z z₀ →
    ∃ (z : Fin 2 → ValuationSubring X.Ω) (T : Fin 2 → Finset X.Ω),
      (∀ i, X.IsRational Z (z i) ∧ X.VanishAt Z (z i) (T i)) ∧
      ∀ η y, IsPlace X.k η → y ^ p ∈ Z ⊔ X.geometric →
        X.HasDivisorMod p (y ^ p) (X.fibre X.geometric η) → ∃ i, SplitsOver X Z (T i) y

variable {X} in
def alongSection {l : ℕ} [Fact l.Prime] {K : X.Cover} {z : ValuationSubring X.Ω}
    (R : X.TwistedLocalSystem l K z) (S : X.Cover) :
    (S ⊔ K).fixingSubgroup →* Matrix (Fin R.rank) (Fin R.rank) ℚ_[l] :=
  R.ρ.comp (Subgroup.inclusion (IntermediateField.fixingSubgroup_antitone le_sup_right))

def ChernClassObstructs : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (S K : X.Cover) (z : ValuationSubring X.Ω)
    (R : X.TwistedLocalSystem l K z), l ≡ 1 [MOD p] → ¬ l ≡ 1 [MOD p ^ 2] →
    (∃ ζ : X.k, IsPrimitiveRoot ζ p) → X.IsSection S → X.IsRational ⊥ z → K ≤ X.geometric →
    ¬ p ∣ Module.finrank X.F K → ¬ X.KillsChernClass p S z → DimensionsDivisible p (alongSection R S)

def SectionsAreTame : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (S K : X.Cover) (z : ValuationSubring X.Ω)
    (R : X.TwistedLocalSystem l K z), X.IsSection S → X.IsRational ⊥ z → K ≤ X.geometric →
    FiniteDimensional X.F K → HasTameRelations p (alongSection R S)

def HasFrobenius : Prop :=
  ∃ (φ : X.Galois) (f : ℕ), 0 < f ∧ ∀ (n : ℕ) (ζ : X.Ω), ¬ p ∣ n → ζ ^ n = 1 → φ ζ = ζ ^ p ^ f

def SameOnConstants (γ δ : X.Galois) : Prop := ∀ a : X.Ω, IsAlgebraic X.k a → γ a = δ a

def ApproximatesByPoints : Prop :=
  ∀ (l : ℕ) (S : X.Cover), l.Prime → l ≠ p → X.IsSection S → X.NeighbourhoodsPrimeTo l S →
    ∃ δ ∈ S.fixingSubgroup, IsProElement l δ ∧ (∀ n : ℕ, X.IsNoninertial (δ ^ l ^ n)) ∧
      δ ∈ closure {γ | IsProElement l γ ∧ SameOnConstants X γ δ ∧
        ∃ η : ValuationSubring X.Ω, IsPlace X.k η ∧ γ • η = η}

def LiftsProElements : Prop :=
  ∀ (l : ℕ) (Z : X.Cover) (v : ValuationSubring X.Ω), l.Prime → X.IsGaloisFixed Z v →
    ∀ δ ∈ (Z ⊓ X.geometric).fixingSubgroup, IsProElement l δ →
      ∃ γ ∈ Z.fixingSubgroup, IsProElement l γ ∧ SameOnConstants X γ δ ∧ γ • v = v

end MainClauses.AnabelianReciprocity.PadicSection.Count
