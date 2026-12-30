import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

namespace PadicSections
namespace G

open B

variable (k F : Type) [Field k] [Field F] [Algebra k F]

def twU (S : Finset (HPlace k F)) (n : ℕ) : Subgroup Fˣ where
  carrier := {f | ∃ D : HDiv k F, IsDivOf k F (f : F) D ∧ ∀ V, V ∉ S → (n : ℤ) ∣ D V}
  one_mem' := ⟨0, fun V t _ => by simp, fun _ _ => dvd_zero _⟩
  mul_mem' := by
    rintro f g ⟨D, hD, hDn⟩ ⟨E, hE, hEn⟩
    refine ⟨D + E, fun V t ht => ?_, fun V hV => ?_⟩
    · rw [Units.val_mul, map_mul, hD V t ht, hE V t ht, Finsupp.add_apply,
        zpow_add₀ (Voc_unif_ne_zero V ht)]
    · rw [Finsupp.add_apply]; exact dvd_add (hDn V hV) (hEn V hV)
  inv_mem' := by
    rintro f ⟨D, hD, hDn⟩
    refine ⟨-D, fun V t ht => ?_, fun V hV => ?_⟩
    · rw [Units.val_inv_eq_inv_val, map_inv₀, hD V t ht, Finsupp.neg_apply, zpow_neg]
    · rw [Finsupp.neg_apply]; exact (dvd_neg).2 (hDn V hV)

def twPow (n : ℕ) : Subgroup Fˣ := (powMonoidHom n : Fˣ →* Fˣ).range

def galoisInertiaSet (E : Type) [Field E] [Algebra F E] (W : ValuationSubring E) : Set (E ≃ₐ[F] E) :=
  {σ | (∀ a : E, σ a ∈ W ↔ a ∈ W) ∧ ∀ a : E, a ∈ W → W.valuation (σ a - a) < 1}

def twOverS (S : Finset (HPlace k F)) (E : Type) [Field E] [Algebra F E]
    (W : ValuationSubring E) : Prop :=
  ∃ V ∈ S, W.comap (algebraMap F E) = V.1

def twHyp (g n : ℕ) : Prop :=
  IsAlgClosed k ∧ IsFunField k F ∧ IsGenus k F (g : ℤ) ∧ 1 ≤ n ∧ (n : k) ≠ 0

def TwS1Unr : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (S : Finset (HPlace k F)) (g n : ℕ),
    twHyp k F g n → ∀ f ∈ twU k F S n,
    ∀ (E : Type) [Field E] [Algebra F E] [Algebra k E] [IsScalarTower k F E]
      [FiniteDimensional F E] [IsGalois F E] (y : E),
      y ^ n = algebraMap F E (f : F) → IntermediateField.adjoin F {y} = ⊤ →
      ∀ W : HPlace k E, ¬ twOverS k F S E W.1 → galoisInertiaSet F E W.1 = {1}

def TwS1Conv : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (S : Finset (HPlace k F)) (g n : ℕ),
    twHyp k F g n → ∀ f : Fˣ,
    ∀ (E : Type) [Field E] [Algebra F E] [Algebra k E] [IsScalarTower k F E]
      [FiniteDimensional F E] [IsGalois F E] (y : E),
      y ^ n = algebraMap F E (f : F) → IntermediateField.adjoin F {y} = ⊤ →
      (∀ W : HPlace k E, ¬ twOverS k F S E W.1 → galoisInertiaSet F E W.1 = {1}) → f ∈ twU k F S n

def TwS2Count : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (S : Finset (HPlace k F)) (g n : ℕ),
    twHyp k F g n → PadicSections.V.IsAlgebraicOverFiniteField k →
    Finite (twU k F S n ⧸ (twPow F n).subgroupOf (twU k F S n)) ∧
    Nat.card (twU k F S n ⧸ (twPow F n).subgroupOf (twU k F S n)) = n ^ (2 * g + (S.card - 1))

def KummerCoverHurwitzFormula : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (S : Finset (HPlace k F)) (g l : ℕ),
    twHyp k F g l → l.Prime → ∀ f ∈ twU k F S l, f ∉ twPow F l →
    ∀ D : HDiv k F, IsDivOf k F (f : F) D →
    ∀ (E : Type) [Field E] [Algebra F E] [Algebra k E] [IsScalarTower k F E] (y : E),
      y ^ l = algebraMap F E (f : F) → IntermediateField.adjoin F {y} = ⊤ →
      IsFunField k E ∧
      (∀ gE : ℤ, IsGenus k E gE →
        2 * gE - 2 = (l : ℤ) * (2 * g - 2) + ((l : ℤ) - 1) * ((S.filter fun V => ¬ (l : ℤ) ∣ D V).card : ℤ)) ∧
      ({W : HPlace k E | twOverS k F S E W.1}.ncard : ℤ) =
        (l : ℤ) * S.card - ((l : ℤ) - 1) * ((S.filter fun V => ¬ (l : ℤ) ∣ D V).card : ℤ)

end G
end PadicSections
