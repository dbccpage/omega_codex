import Gln.AnabelianGeometry.Foundations.Statements.Tripod.Hypotheses

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots

def IsOrdinaryPlace {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (E : Polynomial ℤ) (a : ℕ)
    {H : Subgroup (HE.GK K)} (F₁ : IntermediateField K (HE.Cl K)) (τ : H → RamifiedWittVector p E (kF (K := K) p))
    (w : ValuationSubring (HE.Cl K)) : Prop :=
  ∃ (g : H) (n : ℕ), g.1 ∈ F₁.fixingSubgroup ∧ HE.Fr p g.1 w (a * n) ∧ ¬ pw p E (kF (K := K) p) ∣ τ g

abbrev WittDigitGaloisAction {K : Type} [Field K] (p : ℕ) [Fact p.Prime] (E : Polynomial ℤ) (g : HE.GK K) :
    RamifiedWittVector p E (HE.Cl K) →+* RamifiedWittVector p E (HE.Cl K) :=
  wm p E (g : HE.Cl K →+* HE.Cl K)

def FiniteConstantFieldStatement : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (ka K : Type) [Field ka] [Finite ka] [Field K] [CharP K p]
    [Algebra ka K], IsFunField ka K →
    ∀ (E : Polynomial ℤ) (a : ℕ) (F₁ : IntermediateField K (HE.Cl K)) (S₁ : Set (ValuationSubring F₁))
    (y : HE.Cl K) (A : FrobeniusPsiRing) (ι : A.Γ →+* RamifiedWittVector p E (HE.Cl K)) (d : A.Γ →+ A.Γ) (H : Subgroup (HE.GK K))
    (τ δ : H → RamifiedWittVector p E (kF (K := K) p)) (Φ Ψ N : A.M),
    Eis p E → 1 ≤ a → FiniteDimensional K F₁ → S₁.Finite → IsPBasis₂ p F₁.toSubfield y →
    IsWittFrame p E (SubfieldWithFiniteConstants p (F₁ : Set (HE.Cl K)) a) y a A ι → IsFrobeniusCompatibleDerivation A d → F₁.fixingSubgroup ≤ H →
    (∀ w, Gd F₁ S₁ w → IsIntegralPBasis p F₁.toSubfield y w) →
    CrystalMatrixHypotheses p E a ι F₁ S₁ d τ δ Φ Ψ N →
    (∃ w, Gd F₁ S₁ w ∧ IsOrdinaryPlace p E a F₁ τ w) →
    Set.Finite ((fun w : ValuationSubring (HE.Cl K) => w.comap (algebraMap F₁ (HE.Cl K))) ''
      {w | Gd F₁ S₁ w ∧ ¬ IsOrdinaryPlace p E a F₁ τ w}) ∧
    ∃ (P : A.Mˣ) (b c : A.Γˣ) (B : A.Γ) (α β : (RamifiedWittVector p E (HE.Cl K))ˣ),
      IsNormalTriangularForm A Φ P b c B ∧
      fr p E (HE.Cl K) a α * ι b = α ∧ fr p E (HE.Cl K) a β * ι c = β ∧
      ∀ g : HE.GK K, (∀ x ∈ SubfieldWithFiniteConstants p (F₁ : Set (HE.Cl K)) a, g x = x) →
        ∃ u v : RamifiedWittVector p E (kF (K := K) p),
          wm p E (kF (K := K) p).subtype u * WittDigitGaloisAction p E g α = α ∧
          wm p E (kF (K := K) p).subtype v * WittDigitGaloisAction p E g β = β ∧
          fr p E (kF (K := K) p) a u = u ∧ fr p E (kF (K := K) p) a v = v ∧
          (∀ w, Gd F₁ S₁ w → IsOrdinaryPlace p E a F₁ τ w → HE.InertAt g w → u = 1) ∧
          (∀ w (n : ℕ) (hg : g ∈ H), Gd F₁ S₁ w → IsOrdinaryPlace p E a F₁ τ w → HE.Fr p g w (a * n) →
            τ ⟨g, hg⟩ = u + ((p : RamifiedWittVector p E (kF (K := K) p)) ^ a) ^ n * v ∧
            δ ⟨g, hg⟩ = ((p : RamifiedWittVector p E (kF (K := K) p)) ^ a) ^ n * u * v) ∧
      ∀ n : ℕ, ∃ T : Finset (HE.Cl K), ∀ g : HE.GK K, (∀ x ∈ SubfieldWithFiniteConstants p (F₁ : Set (HE.Cl K)) a, g x = x) →
        (∀ x ∈ T, g x = x) → pw p E (HE.Cl K) ^ n ∣ (α : RamifiedWittVector p E (HE.Cl K)) - WittDigitGaloisAction p E g α ∧
          pw p E (HE.Cl K) ^ n ∣ (β : RamifiedWittVector p E (HE.Cl K)) - WittDigitGaloisAction p E g β

end AffineCurveCorrespondences
end G
end PadicSections
