import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace G

open B

def CharacterSumFiniteAbelian : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Finite G] (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (l m : ℕ), l.Prime → l ≠ p → m < l →
    ∀ (W : Finset G) (X : Fin m → Subgroup (Multiplicative G →* kˣ)),
      (∀ i, ¬ ∀ ch : Multiplicative G →* kˣ, ch ^ l = 1 → ch ∈ X i) →
      (∀ E : Finset G, (0 : G) ∉ E → E.card ≤ 2 ^ m * p ^ (Nat.card G).factorization p →
        ∃ c ∈ W, ∀ e ∈ E, c + e ∉ W) →
      ∃ ch : Multiplicative G →* kˣ, (∀ i, ch ∉ X i) ∧
        ∑ w ∈ W, ((ch (Multiplicative.ofAdd w) : kˣ) : k) ≠ 0

def HurwitzInequality : Prop :=
  ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E] [Algebra k E]
    [IsScalarTower k F E], IsFunField k F → IsFunField k E → FiniteDimensional F E →
    Algebra.IsSeparable F E → ∀ gF gE : ℤ, IsGenus k F gF → IsGenus k E gE →
      (Module.finrank F E : ℤ) * (gF - 1) ≤ gE - 1

def AutomorphismGroupRigidity : Prop :=
  ∀ (k M : Type) [Field k] [IsAlgClosed k] [Field M] [Algebra k M] (p : ℕ) [Fact p.Prime] [CharP k p],
    IsFunField k M → ∀ (De : Subgroup (M ≃ₐ[k] M)), (De : Set (M ≃ₐ[k] M)).Finite →
    ∀ (C : IntermediateField k M), IntermediateField.fixedField De ≤ C →
    ∀ g : ℤ, IsGenus k C g → 2 ≤ g → ∀ l : ℕ, l.Prime → ¬ l ∣ p * Nat.card De →
    ∀ de ∈ De,
      (∀ f : C, f ≠ 0 → (∀ V : HPlace k C, ∃ w : C, V.1.valuation f = (V.1.valuation w) ^ l) →
        ∃ w : M, w ^ l = de (f : M) / (f : M)) →
      ∀ c ∈ C, de c = c

end G
end PadicSections
