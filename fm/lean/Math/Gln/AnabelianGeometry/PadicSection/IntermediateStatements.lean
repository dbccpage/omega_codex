import Gln.AnabelianGeometry.PadicSection.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection
open SectionsAndComplements.FunctionField₂
open scoped Pointwise IntermediateField

namespace Curve
variable {p : ℕ} [Fact p.Prime] (X : Curve p)

def VanishAt (Z : X.Cover) (z : ValuationSubring X.Ω) (T : Finset X.Ω) : Prop :=
  ∀ t ∈ T, t ∈ Z ⊔ X.geometric ∧ t ∈ z.nonunits

def HasResolution : Prop :=
  ∀ Z₀ z T, X.IsEtale Z₀ → X.IsRational Z₀ z → X.VanishAt Z₀ z T →
    ∃ Z v, Z₀ ≤ Z ∧ X.IsEtale Z ∧ Z ⊓ X.geometric = Z₀ ⊓ X.geometric ∧ X.IsRational Z z ∧
      X.IsTypeTwo v ∧ (∀ t ∈ T, t ∈ v) ∧ X.IsGaloisFixed Z v ∧ 2 ≤ X.genusAt (Z ⊔ X.geometric) v

def IsNoninertial (γ : X.Galois) : Prop := ∃ (n : ℕ) (ζ : X.Ω), ¬ p ∣ n ∧ ζ ^ n = 1 ∧ γ ζ ≠ ζ

def ExcisionFormula (Z Z' : X.Cover) (v : ValuationSubring X.Ω) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (γ : X.Galois) (d : ℕ), l ≡ 1 [MOD p] → γ ∈ Z'.fixingSubgroup →
    IsProElement l γ → X.IsNoninertial γ → γ • v = v →
    ∃ B : Finset (Polynomial ℚ_[l]), (∀ b ∈ B, b.eval 1 ≠ 0) ∧
      ∀ (y : X.Ω) (P P' : Polynomial ℚ_[l]), y ≠ 0 → y ^ p ∈ Z ⊔ X.geometric →
        γ y / y ∈ Z ⊔ X.geometric → (∀ σ ∈ (Z ⊔ X.geometric).fixingSubgroup, σ • v = v → σ y = y) →
        X.HasCharpoly l (Z ⊔ X.geometric ⊔ X.F⟮y⟯) γ P →
        X.HasCharpoly l (Z' ⊔ X.geometric ⊔ X.F⟮y⟯) γ P' → P.natDegree ≤ d → P'.natDegree ≤ d →
        ∃ b ∈ B, ∃ b' ∈ B, (y ∈ Z ⊔ X.geometric → P' * b = P ^ 2 * b') ∧
          (y ∉ Z ⊔ X.geometric → P' * b = (.X - 1) ^ (p - 1) * P ^ 2 * b')

def HasExcision : Prop :=
  ∀ Z₀ z T, X.IsEtale Z₀ → Z₀ ⊓ X.geometric = ⊥ → X.IsRational Z₀ z → X.VanishAt Z₀ z T →
    ∃ Z Z' v, Z₀ ≤ Z ∧ Z ≤ Z' ∧ X.IsEtale Z' ∧ Z' ⊓ X.geometric = Z ⊓ X.geometric ∧
      ¬ p ∣ Module.finrank X.F ↥(Z ⊓ X.geometric) ∧ X.IsTypeTwo v ∧ (∀ t ∈ T, t ∈ v) ∧
      X.IsGaloisFixed Z' v ∧ X.ExcisionFormula Z Z' v

structure TwistedLocalSystem (l : ℕ) [Fact l.Prime] (K : X.Cover) (z : ValuationSubring X.Ω) where
  rank : ℕ
  ρ : K.fixingSubgroup →* Matrix (Fin rank) (Fin rank) ℚ_[l]
  continuous : Continuous ρ
  unramified : ∀ (w : ValuationSubring X.Ω) (σ : K.fixingSubgroup), IsPlace X.k w →
    w ∉ X.fibre ⊥ z → Inertial w σ.1 → ρ σ = 1
  scalar : ∀ σ : K.fixingSubgroup, Inertial z σ.1 → ∃ c : ℚ_[l], c ^ p = 1 ∧ ρ σ = c • 1
  primitive : ∃ (σ : K.fixingSubgroup) (c : ℚ_[l]), Inertial z σ.1 ∧ IsPrimitiveRoot c p ∧ ρ σ = c • 1

structure IsConvolutionFamily (z : ValuationSubring X.Ω) (Z₀ : X.Cover)
    (y : ValuationSubring X.Ω → X.Ω) : Prop where
  pow_mem : ∀ η, IsPlace X.k η → y η ^ p ∈ Z₀ ⊔ X.geometric
  divisor : ∀ η, IsPlace X.k η → X.HasDivisorMod p (y η ^ p) (X.fibre X.geometric η)
  equivariant : ∀ η, IsPlace X.k η → ∀ γ ∈ Z₀.fixingSubgroup, γ • η ∈ X.fibre X.geometric η →
    γ (y η) / y η ∈ Z₀ ⊔ X.geometric
  cohomology : ∀ (l : ℕ) [Fact l.Prime] (Z : X.Cover), l ≡ 1 [MOD p] → Z₀ ≤ Z → X.IsEtale Z →
    ∃ (m : ℕ) (R : Fin m → X.TwistedLocalSystem l (Z ⊓ X.geometric) z),
      ∀ (η : ValuationSubring X.Ω) (δ : (Z ⊓ X.geometric).fixingSubgroup) (γ : X.Galois),
        IsPlace X.k η → δ.1 • η = η → IsProElement l δ.1 → γ ∈ Z.fixingSubgroup →
        IsProElement l γ → (∀ a : X.Ω, IsAlgebraic X.k a → γ a = δ.1 a) →
        ∃ P, X.HasCharpoly l (Z ⊔ X.geometric) γ P ∧
          X.HasCharpoly l (Z ⊔ X.geometric ⊔ X.F⟮y η⟯) γ (P * ∏ i, ((R i).ρ δ).charpoly)

def NeighbourhoodsPrimeTo (n : ℕ) (S : X.Cover) : Prop :=
  ∀ Y ≤ S, FiniteDimensional X.F Y → X.IndexPrimeTo n Y

end Curve

def ResolutionStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Curve p), 5 ≤ p → HasGoodReduction p X.k X.F → X.HasResolution

def ExcisionStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Curve p), 5 ≤ p → X.HasResolution → X.HasExcision

def MiddleConvolutionStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Curve p) (z : ValuationSubring X.Ω), 5 ≤ p →
    (∃ ζ : X.k, IsPrimitiveRoot ζ p) → X.IsRational ⊥ z →
    ∃ Z₀ y, X.IsEtale Z₀ ∧ Z₀ ⊓ X.geometric = ⊥ ∧ (∃ z₀, X.IsRational Z₀ z₀) ∧
      X.IsConvolutionFamily z Z₀ y

def RoquetteLichtenbaumConsequence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Curve p) (S : X.Cover), p ≠ 2 → X.IsSection S →
    (∀ K ≤ X.geometric, FiniteDimensional X.F K → ∀ z, X.IsRational K z →
      ∃ f ∈ S ⊔ K, X.HasDivisorMod p f (X.fibre K z)) → X.IndexPrimeTo p ⊥

def StixIndexTheorem : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Curve p) (l : ℕ) (S : X.Cover), l.Prime → l ≠ 2 → l ≠ p →
    X.IsSection S → X.IndexPrimeTo l ⊥

def CountStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Curve p) (S Z₀ : X.Cover) (z : ValuationSubring X.Ω)
    (y : ValuationSubring X.Ω → X.Ω), 5 ≤ p → (∃ ζ : X.k, IsPrimitiveRoot ζ p) → X.IsSection S →
    X.IsRational ⊥ z → X.HasExcision → (∀ l, l.Prime → l ≠ 2 → l ≠ p → X.NeighbourhoodsPrimeTo l S) →
    X.IsEtale Z₀ → Z₀ ⊓ X.geometric = ⊥ → (∃ z₀, X.IsRational Z₀ z₀) →
    X.IsConvolutionFamily z Z₀ y → X.KillsChernClass p S z

def PointStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Curve p) (S : X.Cover), 5 ≤ p → X.IsSection S →
    X.NeighbourhoodsPrimeTo p S → ∃ z, X.IsRational S z ∧ ∀ w, X.IsRational S w → w ∈ X.fibre S z

end MainClauses.AnabelianReciprocity.PadicSection
