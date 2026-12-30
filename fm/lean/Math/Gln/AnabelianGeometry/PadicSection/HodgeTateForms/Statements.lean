import Gln.AnabelianGeometry.PadicSection.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Forms
open SectionsAndComplements.FunctionField₂ IsLocalRing KaehlerDifferential
open scoped Pointwise

abbrev primeClosure (R : Type) [Field R] := algebraicClosure (⊥ : Subfield R) R

section
variable {p : ℕ} [Fact p.Prime] (X : Curve p) (Y : X.Cover) (v : ValuationSubring X.Ω)

def geometricGenus : Cardinal := genus (algebraicClosure X.k ↥(Y ⊔ X.geometric)) ↥(Y ⊔ X.geometric)

abbrev integers : ValuationSubring ↥(Y ⊔ X.geometric) := v.comap (algebraMap _ X.Ω)

abbrev SpecialFibre := ResidueField (integers X Y v)

structure IsGoodAt (g : ℕ) : Prop where
  isEtale : X.IsEtale Y
  isTypeTwo : X.IsTypeTwo v
  genus_eq : geometricGenus X Y = g
  genusAt_eq : X.genusAt (Y ⊔ X.geometric) v = g
  isCurve : IsCurve (primeClosure (SpecialFibre X Y v)) (SpecialFibre X Y v)
  unique : ∀ σ : X.Galois, σ • v ∈ X.fibre (Y ⊔ X.geometric) v

def IsNewOrdinary (γ : X.Galois) : Prop :=
  ∀ f f' : integers X Y v, (f'.1 : X.Ω) = γ f.1 →
    D (primeClosure (SpecialFibre X Y v)) _ (residue _ f) ∈ regular _ (SpecialFibre X Y v) →
    D (primeClosure (SpecialFibre X Y v)) (SpecialFibre X Y v) (residue _ f') = D _ _ (residue _ f)

structure IsHeisenbergCover (g : ℕ) (Γ : Subgroup X.Galois) (γ c : Γ) : Prop where
  good : IsGoodAt X Y v g
  genus_gt : 16 < g
  le : Γ ≤ X.geometric.fixingSubgroup
  apply_mem : ∀ σ ∈ Γ, ∀ f ∈ Y, σ f ∈ Y
  central : ∀ σ ∈ Γ, ∀ f ∈ Y, σ (γ.1 f) = γ.1 (σ f)
  order_coprime : ∃ l, ¬ p ∣ l ∧ γ.1 ^ l ∈ Y.fixingSubgroup
  order_ge : ∀ i : ℕ, 0 < i → i < 5 → γ.1 ^ i ∉ Y.fixingSubgroup ∧ c.1 ^ i ∉ Y.fixingSubgroup
  ordinary : IsNewOrdinary X Y v γ
  inertia : ∀ σ ∈ Y.fixingSubgroup, (∀ a ∈ v, IsAlgebraic X.k a → σ a - a ∈ v.nonunits) →
    ∀ f ∈ Y ⊔ X.geometric, f ∈ v → σ f - f ∈ v.nonunits
  large : ∀ (E V : Type) [Field E] [CharZero E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (ρ : Representation E Γ V), (∀ σ : Γ, σ.1 ∈ Y.fixingSubgroup → ρ σ = 1) → ρ c ≠ 1 →
    (Nat.log p (2 * g) + 1) * (Module.finrank ℚ_[p] X.k * Module.finrank X.F ↥(Y ⊓ X.geometric)) <
      Module.finrank E V

end

def CartierStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ R : Type) [Field κ] [IsAlgClosed κ] [CharP κ p] [Field R] [Algebra κ R],
    IsCurve κ R → ∃ C : Ω[R⁄κ] →+ Ω[R⁄κ], (∀ (f : R) ω, C (f ^ p • ω) = f • C ω) ∧
      (∀ f : R, C (f ^ (p - 1) • D κ R f) = D κ R f) ∧ (∀ ω, C ω = 0 ↔ ∃ f, ω = D κ R f) ∧
      ∀ ω ∈ regular κ R, C ω ∈ regular κ R

def ZerosStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ R : Type) [Field κ] [IsAlgClosed κ] [CharP κ p] [Field R] [Algebra κ R]
    (g : ℕ) (P : ValuationSubring R), IsCurve κ R → genus κ R = g → IsPlace κ P →
    ∀ t ∈ P.nonunits, ∀ a ∈ P, (t ^ (2 * g - 1) * a) • D κ R t ∈ regular κ R → a • D κ R t = 0

def PRankAtMost {p : ℕ} [Fact p.Prime] (X : Curve p) (Y : X.Cover) (v : ValuationSubring X.Ω) (g : ℕ) :
    Prop :=
  ∀ (Z : X.Cover) (n : ℕ) (χ : (Y ⊔ X.geometric).fixingSubgroup →* Multiplicative (Fin n → ZMod p)),
    X.IsEtale Z → Function.Surjective χ → (∀ σ, σ.1 ∈ Z.fixingSubgroup → χ σ = 1) →
    (∀ σ, Inertial v σ.1 → χ σ = 1) → n ≤ g

end MainClauses.AnabelianReciprocity.PadicSection.Forms
