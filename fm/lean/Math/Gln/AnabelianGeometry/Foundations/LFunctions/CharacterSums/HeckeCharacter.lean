import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.TwistedSums

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

def IsResidueNormOfValue (F' K' : Type) [Field F'] [Fintype F'] [Field K'] [Algebra F' K']
    (Si : Finset (B.HPlace F' K')) (y : K') (nv : B.HPlace F' K' → F'ˣ) : Prop :=
  ∀ V : B.HPlace F' K', V ∉ Si → 0 < V.deg →
    V.1.valuation (y ^ ((Fintype.card F' ^ V.deg - 1) / (Fintype.card F' - 1)) -
      algebraMap F' K' (nv V : F')) < 1

def IsEffectiveDivisorSetOfDegree {F' K' : Type} [Field F'] [Field K'] [Algebra F' K']
    (Si : Finset (B.HPlace F' K')) (n : ℕ) (E : Finset (B.HDiv F' K')) : Prop :=
  ∀ D : B.HDiv F' K', D ∈ E ↔
    (∀ V, 0 ≤ D V) ∧ (∀ V ∈ D.support, V ∉ Si ∧ 0 < V.deg) ∧ D.deg = (n : ℤ)

def characterOnEffectiveDivisor {F' K' : Type} [Field F'] [Field K'] [Algebra F' K'] (nv : B.HPlace F' K' → F'ˣ)
    (ch : F'ˣ →* ℂˣ) (D : B.HDiv F' K') : ℂ :=
  D.prod fun V m => ((ch (nv V) : ℂˣ) : ℂ) ^ m.toNat

def lFunctionCoeff {F' K' : Type} [Field F'] [Field K'] [Algebra F' K'] (nv : B.HPlace F' K' → F'ˣ)
    (ch : F'ˣ →* ℂˣ) (E : Finset (B.HDiv F' K')) : ℂ :=
  ∑ D ∈ E, characterOnEffectiveDivisor nv ch D

def ExistsResidueNorms : Prop :=
  ∀ (F' K' : Type) [Field F'] [Fintype F'] [Field K'] [Algebra F' K']
    (Si : Finset (B.HPlace F' K')) (y : K'),
    B.IsFunField F' K' → y ≠ 0 → (∀ V : B.HPlace F' K', V ∉ Si → V.1.valuation y = 1) →
    ∃ nv : B.HPlace F' K' → F'ˣ, IsResidueNormOfValue F' K' Si y nv

def FiniteEffectiveDivisorsOfDegree : Prop :=
  ∀ (F' K' : Type) [Field F'] [Fintype F'] [Field K'] [Algebra F' K']
    (Si : Finset (B.HPlace F' K')), B.IsFunField F' K' →
    ∀ n : ℕ, ∃ E : Finset (B.HDiv F' K'), IsEffectiveDivisorSetOfDegree Si n E

def EulerProductNewtonRelations : Prop :=
  ∀ (F' K' : Type) [Field F'] [Field K'] [Algebra F' K']
    (Si : Finset (B.HPlace F' K')) (nv : B.HPlace F' K' → F'ˣ) (ch : F'ˣ →* ℂˣ)
    (E : ℕ → Finset (B.HDiv F' K')) (Zs : ℕ → Finset (B.HPlace F' K')),
    (∀ n, IsEffectiveDivisorSetOfDegree Si n (E n)) →
    (∀ k, 1 ≤ k → ∀ V : B.HPlace F' K', V ∈ Zs k ↔ V ∉ Si ∧ 0 < V.deg ∧ V.deg ∣ k) →
    ∀ n : ℕ, 1 ≤ n →
      (n : ℂ) * lFunctionCoeff nv ch (E n) = ∑ k ∈ Finset.Icc 1 n, twistedPlaceSum (Zs k) nv ch k * lFunctionCoeff nv ch (E (n - k))

def DivisorSumVanishing : Prop :=
  ∀ (F' K' : Type) [Field F'] [Fintype F'] [Field K'] [Algebra F' K'] (g₀ : ℤ)
    (Si : Finset (B.HPlace F' K')) (y : K') (nv : B.HPlace F' K' → F'ˣ) (ch : F'ˣ →* ℂˣ),
    B.IsFunField F' K' → B.IsGenus F' K' g₀ → y ≠ 0 →
    (∀ V : B.HPlace F' K', V ∉ Si → V.1.valuation y = 1) → IsResidueNormOfValue F' K' Si y nv →
    (¬ ∃ c : ℂ, ∀ V : B.HPlace F' K', V ∉ Si → 0 < V.deg → ((ch (nv V) : ℂˣ) : ℂ) = c ^ V.deg) →
    ∀ (n : ℕ) (E : Finset (B.HDiv F' K')), 2 * g₀ - 2 + ∑ V ∈ Si, (V.deg : ℤ) < n →
      IsEffectiveDivisorSetOfDegree Si n E → lFunctionCoeff nv ch E = 0

def InverseRootsOfNewtonRelations : Prop :=
  ∀ (N : ℕ) (A S : ℕ → ℂ), A 0 = 1 → (∀ n, N < n → A n = 0) →
    (∀ n : ℕ, 1 ≤ n → (n : ℂ) * A n = ∑ k ∈ Finset.Icc 1 n, S k * A (n - k)) →
    ∃ zs : Multiset ℂ, Multiset.card zs ≤ N ∧ ∀ j : ℕ, 1 ≤ j → S j = -(zs.map (· ^ j)).sum

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
