import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator

universe u

namespace PadicSections
namespace O
open PadicSections.B

variable (k F : Type u) [Field k] [Field F] [Algebra k F]

def HasSpecialDivisorGenusSubOne (g : ℤ) (r : ℕ) : Prop :=
  ∃ c0 : HDiv k F, c0.deg = g - 1 ∧ r < Module.finrank k (LSp c0)

def Unram (E : Type u) [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E] : Prop :=
  ∀ (W : HPlace k E) (V : HPlace k F), V.1 = W.1.comap (algebraMap F E) →
    ∀ t : F, IsUnif V t → IsUnif W (algebraMap F E t)

variable {k F}

def CartierInjectiveOnMultiples (q l : ℕ) (M : HDiv k F) : Prop :=
  ∀ C : KaehlerDifferential k F →+ KaehlerDifferential k F, IsCartier q C →
    ∀ j : ℤ, ¬ (l : ℤ) ∣ j → ∀ D : HDiv k F, D - j • M ∈ Prin k F →
      ∀ ω ∈ BoundedPoleForms k F ((q : ℤ) • D), C ω = 0 → ω = 0

def MultiplesNotDegreeTwoDifference (l : ℕ) (M : HDiv k F) : Prop :=
  ∀ j : ℤ, ¬ (l : ℤ) ∣ j → ∀ P₁ P₂ Q₁ Q₂ : HPlace k F,
    j • M - (Finsupp.single P₁ 1 + Finsupp.single P₂ 1 - Finsupp.single Q₁ 1 -
      Finsupp.single Q₂ 1) ∉ Prin k F

def OrdIII (q l : ℕ) (f : F) : Prop :=
  ∀ e : ℕ, 1 ≤ e → e ≤ 3 → ∀ φ : F →ₐ[k] F,
    Module.finrank φ.fieldRange F = q ^ e → (∀ x : F, ∃ n : ℕ, x ^ (q ^ n) ∈ φ.fieldRange) →
      ¬ ∃ h : F, φ f = f * h ^ l

variable (q : ℕ)

def OrdinaryFirstCover : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → IsFunField k F → ∀ g : ℤ, IsGenus k F g → 2 ≤ g → ∀ r : ℕ,
    ∃ (N s : ℕ) (A : Fin s → HDiv k F) (f : Fin s → F), 0 < N ∧ N.Coprime q ∧
      (∀ j, (A j).deg = 0 ∧ f j ≠ 0 ∧ IsDivOf k F (f j) (N • A j)) ∧
      ∀ (E : Type u) [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E],
        IsFunField k E → FiniteDimensional F E → Unram k F E →
        (∀ j, ∃ z : E, z ^ N = algebraMap F E (f j)) →
        ∀ gE : ℤ, IsGenus k E gE → HasSpecialDivisorGenusSubOne k E gE r

def OrdinaryPrimeOrderClass : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → IsFunField k F → ∀ g : ℤ, IsGenus k F g → 2 ≤ g → HasSpecialDivisorGenusSubOne k F g 2 →
    ∃ L₀ : ℕ, ∀ l : ℕ, l.Prime → L₀ < l → ∃ (M : HDiv k F) (f : F),
      M.deg = 0 ∧ f ≠ 0 ∧ IsDivOf k F f (l • M) ∧ M ∉ Prin k F ∧
      CartierInjectiveOnMultiples (k := k) q l M ∧ MultiplesNotDegreeTwoDifference (k := k) l M ∧ OrdIII (k := k) q l f

def CartierOperatorExists₂ : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → IsFunField k F → ∃ C : KaehlerDifferential k F →+ KaehlerDifferential k F, IsCartier q C

def CartierOnExpansions : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → IsFunField k F → ∀ C : KaehlerDifferential k F →+ KaehlerDifferential k F, IsCartier q C →
    ∀ (V : HPlace k F) (t : F), IsUnif V t → ∀ (ω : KaehlerDifferential k F) (a b : ℕ → k),
      IsFormSer V t ω a → IsFormSer V t (C ω) b → ∀ i, b i ^ q = a (q * (i + 1) - 1)

def CartierCoefficientsSpan : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → IsFunField k F → ∀ VV : Submodule k (KaehlerDifferential k F),
    (∀ C : KaehlerDifferential k F →+ KaehlerDifferential k F, IsCartier q C →
      (∀ ω ∈ VV, C ω ∈ VV) ∧ ∀ ω ∈ VV, C ω = 0 → ω = 0) →
    ∀ (V : HPlace k F) (t : F), IsUnif V t → ∀ N : ℕ, ∀ ω ∈ VV, ∀ a : ℕ → k,
      IsFormSer V t ω a → (∀ i, q ^ N ∣ i + 1 → a i = 0) → ω = 0

def DlogHolomorphic : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → IsFunField k F → ∀ (f : F) (D : HDiv k F), f ≠ 0 → IsDivOf k F f (q • D) →
      dlog (k := k) f ∈ BoundedPoleForms k F 0

def DlogIndependent : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → IsFunField k F → ∀ (s : ℕ) (f : Fin s → F) (D : Fin s → HDiv k F),
      (∀ i, f i ≠ 0 ∧ IsDivOf k F (f i) (q • D i)) →
      (∀ n : Fin s → ℤ, ∑ i, n i • D i ∈ Prin k F → ∀ i, (q : ℤ) ∣ n i) →
      LinearIndependent k fun i => dlog (k := k) (f i)

def CartierInjectiveOnNewForms : Prop :=
  ∀ (k F E : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F] [Field E]
    [Algebra k E] [Algebra F E] [IsScalarTower k F E], q.Prime → IsFunField k F → IsFunField k E →
    ∀ l : ℕ, l.Prime → l ≠ q → ∀ c : CycCov (k := k) (F := F) l E,
    ∀ C : KaehlerDifferential k E →+ KaehlerDifferential k E, IsCartier q C →
      (∀ ω ∈ c.new, C ω ∈ c.new) ∧ (CartierInjectiveOnMultiples (k := k) q l c.D → ∀ ω ∈ c.new, C ω = 0 → ω = 0)

end O
end PadicSections
