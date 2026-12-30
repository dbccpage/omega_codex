import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.Model
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelPowers
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.OneOrbitStatement

universe u

namespace PadicSections
namespace O
open PadicSections.B

variable (q : ℕ)

def NoFunctionDegreeLeTwo (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ D : HDiv k F, (∀ V, 0 ≤ D V) → D.deg ≤ 2 → Module.finrank k (LSp D) ≤ 1

def RationalClassCharacters : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ (m : FrobeniusModel q k F) (N : ℕ), 0 < N → N.Coprime q →
      (∀ χ : HDiv k F → k, m.IsRatChar N χ → ∃ M : HDiv k F, M.deg = 0 ∧ N • M ∈ Prin k F ∧
        m.InKer M ∧ ∀ E : HDiv k F, m.IsRat0 E → χ E = m.ch M E) ∧
      (∀ M : HDiv k F, M.deg = 0 → N • M ∈ Prin k F → m.InKer M → m.IsRatChar N (m.ch M)) ∧
      (∀ M M' : HDiv k F, M.deg = 0 → N • M ∈ Prin k F → m.InKer M →
        M'.deg = 0 → N • M' ∈ Prin k F → m.InKer M' →
        ∀ E : HDiv k F, m.IsRat0 E → m.ch (M + M') E = m.ch M E * m.ch M' E) ∧
      (∀ M : HDiv k F, M.deg = 0 → N • M ∈ Prin k F → m.InKer M →
        (∀ E : HDiv k F, m.IsRat0 E → m.ch M E = 1) → M ∈ Prin k F)

def CartierTraceCriterion : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) →
    ∀ (m : FrobeniusModel q k F) (N : ℕ) (M : HDiv k F), 0 < N → N.Coprime q → M.deg = 0 →
      N • M ∈ Prin k F → m.InKer M → M ∉ Prin k F →
      m.cCoef g (m.ch M) ≠ 0 → CartierInjectiveOnOrbit (k := k) q M

def FiniteFieldModelExists : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    Nonempty (FrobeniusModel q k F)

def FunctionFixedByFrobeniusPow : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ (m : FrobeniusModel q k F) (x : F), ∃ n : ℕ, 0 < n ∧ (ConstantPreservingAutPowers.pow m.pi n).σ x = x

def OrdinaryClassExists : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → 2 * g + 1 < (q : ℤ) → NoFunctionDegreeLeTwo k F →
    ∀ (_ : FrobeniusModel q k F) (r : ℕ) (β : Fin r → ConstantPreservingAut₃ k F) (κ : Fin r → ℕ),
      (∀ i c, (β i).σ (algebraMap k F c) = algebraMap k F (c ^ (q ^ κ i))) →
      (∀ i, κ i = 0 → ∃ x : F, (β i).σ x ≠ x) →
    ∃ (m : FrobeniusModel q k F) (N : ℕ) (M : HDiv k F), 1 < N ∧ N.Coprime (2 * q) ∧ M.deg = 0 ∧
      N • M ∈ Prin k F ∧ (∀ n : ℕ, 0 < n → n < N → n • M ∉ Prin k F) ∧ m.InKer M ∧
      m.cCoef g (m.ch M) ≠ 0 ∧
      ∀ (i : Fin r) (f : F), f ≠ 0 → IsDivOf k F f (N • M) →
        ¬ ∃ h : F, (β i).σ f = f ^ (q ^ κ i) * h ^ N

def OrdinaryClassFamily : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → 2 * g + 1 < (q : ℤ) → NoFunctionDegreeLeTwo k F →
    ∀ (r : ℕ) (β : Fin r → ConstantPreservingAut₃ k F) (κ : Fin r → ℕ),
      (∀ i c, (β i).σ (algebraMap k F c) = algebraMap k F (c ^ (q ^ κ i))) →
      (∀ i, κ i = 0 → ∃ x : F, (β i).σ x ≠ x) →
    ∃ (N : ℕ) (M : HDiv k F) (f : F), 1 < N ∧ N.Coprime (2 * q) ∧ M.deg = 0 ∧ f ≠ 0 ∧
      IsDivOf k F f (N • M) ∧ (∀ n : ℕ, 0 < n → n < N → n • M ∉ Prin k F) ∧
      CartierInjectiveOnOrbit (k := k) q M ∧ ∀ i : Fin r, ¬ ∃ h : F, (β i).σ f = f ^ (q ^ κ i) * h ^ N

def SemilinearAutFinite : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → ∀ κ : ℕ,
      {β : ConstantPreservingAut₃ k F | ∀ c : k, β.σ (algebraMap k F c) = algebraMap k F (c ^ (q ^ κ))}.Finite

def NonhyperellipticOfFreeAut : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → 2 * g + 1 < (q : ℤ) →
    ∀ (τ : ConstantPreservingAut₃ k F) (p : ℕ), p.Prime → Odd p →
      (∀ c : k, τ.σ (algebraMap k F c) = algebraMap k F c) → (∀ x : F, (τ.σ : F → F)^[p] x = x) →
      (∃ x : F, τ.σ x ≠ x) → (∀ V : HPlace k F, HPlace.push τ V ≠ V) → NoFunctionDegreeLeTwo k F

end O
end PadicSections
