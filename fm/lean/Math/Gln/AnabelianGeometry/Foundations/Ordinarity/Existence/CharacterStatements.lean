import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.WeilPairingCharacters
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.TraceStatements
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.Statements

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

variable (q : ℕ)

def FrobeniusPowCommutesFixesTorsion : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g →
    ∀ (m₀ : FrobeniusModel q k F) (r : ℕ) (β : Fin r → ConstantPreservingAut₃ k F) (κ : Fin r → ℕ),
      (∀ i c, (β i).σ (algebraMap k F c) = algebraMap k F (c ^ (q ^ κ i))) →
    ∃ (n : ℕ) (hn : 0 < n), (∀ i x, (β i).σ ((m₀.pow n hn).pi.σ x) = (m₀.pow n hn).pi.σ ((β i).σ x)) ∧
      ∀ x : PicardZero k F, (2 * q) • x = 0 → (m₀.pow n hn).piP x = x

def FixedClassesGeometricExistence : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → 2 * g + 1 < (q : ℤ) → NoFunctionDegreeLeTwo k F →
    ∀ (m₁ : FrobeniusModel q k F) (r : ℕ) (β : Fin r → ConstantPreservingAut₃ k F) (κ : Fin r → ℕ),
      (∀ i c, (β i).σ (algebraMap k F c) = algebraMap k F (c ^ (q ^ κ i))) →
      (∀ i, κ i = 0 → ∃ x : F, (β i).σ x ≠ x) →
      (∀ i x, (β i).σ (m₁.pi.σ x) = m₁.pi.σ ((β i).σ x)) →
      (∀ x : PicardZero k F, (2 * q) • x = 0 → m₁.piP x = x) →
    ∃ (b : ℕ) (hb : 0 < b), b.Coprime (2 * q) ∧
      ∃ (e c₀ : PicardZero k F) (c : Fin r → PicardZero k F),
        e ∈ (m₁.pow b hb).G ∧ c₀ ∈ (m₁.pow b hb).G ∧ (∀ i, c i ∈ (m₁.pow b hb).G) ∧
        (∀ t ∈ (m₁.pow b hb).T0, e + t ∈ (m₁.pow b hb).W0 g ↔ t = 0) ∧
        ∀ I : Finset (Fin (r + 1)), I.Nonempty → ∀ t ∈ (m₁.pow b hb).T0,
          e + ∑ j ∈ I, (Fin.cons c₀
            (fun i => PicardZero.push placeDegreeAutInvariant_holds (β i) (c i) - c i) : Fin (r + 1) → PicardZero k F) j
            + t ∉ (m₁.pow b hb).W0 g

def SemilinearDivisorSubNsmulPrincipal : Prop :=
  ∀ (k F : Type u) [Field k] [Field F] [Algebra k F] (β : ConstantPreservingAut₃ k F) (κ N : ℕ) (D : HDiv k F)
    (f h : F), 0 < N → f ≠ 0 → IsDivOf k F f (N • D) → β.σ f = f ^ (q ^ κ) * h ^ N →
    HDiv.push β D - (q ^ κ) • D ∈ Prin k F

end O
end PadicSections
