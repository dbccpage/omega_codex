import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PositiveGenusReductions.TwoFieldStatements
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ReductionStatements

noncomputable section

namespace PadicSections
namespace G

open B

section Vocab

variable {k₁ F : Type} [Field k₁] [Field F] [Algebra k₁ F]

def pointsBelowGaussRings (O : ValuationSubring k₁) (z : F) : Set (ValuationSubring F) :=
  {u | u.comap (algebraMap k₁ F) = O ∧ ∃ W, GrdGauss O z W ∧ u < W}

def hasValueAtPoint (u : ValuationSubring F) (b : F) (c : k₁) : Prop :=
  u.valuation (b - algebraMap k₁ F c) < 1

def samePointClass (O : ValuationSubring k₁) (z : F) (u u' : ValuationSubring F) : Prop :=
  (z ∈ u ∧ z ∈ u' ∧ ∀ b ∈ gaussIntegralClosure O z, ∃ c : k₁, c ∈ O ∧ hasValueAtPoint u b c ∧ hasValueAtPoint u' b c) ∨
    (z ∉ u ∧ z ∉ u' ∧ ∀ b ∈ gaussIntegralClosureInv O z, ∃ c : k₁, c ∈ O ∧ hasValueAtPoint u b c ∧ hasValueAtPoint u' b c)

def hasSameProjectiveValue (O : ValuationSubring k₁) (u u' : ValuationSubring F) (y : F) : Prop :=
  (∃ c : k₁, c ∈ O ∧ hasValueAtPoint u y c ∧ hasValueAtPoint u' y c) ∨ (hasValueAtPoint u y⁻¹ (0 : k₁) ∧ hasValueAtPoint u' y⁻¹ (0 : k₁))

end Vocab

def GenusBoundOnPoints : Prop :=
  ∀ (k₁ F : Type) [Field k₁] [Field F] [Algebra k₁ F] (p : ℕ) (O : ValuationSubring k₁) (z : F),
    GrdSet (k₁ := k₁) p z → ∀ (ι : Type) [Fintype ι] (Wv : ι → ValuationSubring F),
    Function.Injective Wv → (∀ i, GrdGauss O z (Wv i)) → (∀ W, GrdGauss O z W → ∃ i, Wv i = W) →
    ∀ g : ℤ, IsGenus k₁ F g → ∀ gv : ι → ℤ, (∀ i, grdOneGood (algebraMap k₁ F) O (Wv i) (gv i)) →
    ∀ cl : Finset (Finset (ValuationSubring F)), (cl : Set (Finset (ValuationSubring F))).PairwiseDisjoint id →
      (∀ K ∈ cl, ∀ u ∈ K, u ∈ pointsBelowGaussRings O z) → (∀ K ∈ cl, ∀ u ∈ K, ∀ u' ∈ K, samePointClass O z u u') →
      ∑ i, gv i + ∑ K ∈ cl, ((K.card : ℤ) - 1) - Fintype.card ι + 1 ≤ g

def GaussRingsConnected : Prop :=
  ∀ (k₁ F : Type) [Field k₁] [Field F] [Algebra k₁ F] (p : ℕ) (O : ValuationSubring k₁) (z : F),
    GrdSet (k₁ := k₁) p z → GrdRankOne O → ∀ I : Set (ValuationSubring F),
    (∃ W ∈ I, GrdGauss O z W) → (∃ W ∉ I, GrdGauss O z W) →
    ∃ (u u' W W' : ValuationSubring F), u ∈ pointsBelowGaussRings O z ∧ u' ∈ pointsBelowGaussRings O z ∧ GrdGauss O z W ∧
      GrdGauss O z W' ∧ u < W ∧ u' < W' ∧ W ∈ I ∧ W' ∉ I ∧ samePointClass O z u u'

def SeparatingChoiceOnPoints : Prop :=
  ∀ (k₁ F : Type) [Field k₁] [Field F] [Algebra k₁ F] (p : ℕ) (O : ValuationSubring k₁) (z₀ : F),
    GrdSet (k₁ := k₁) p z₀ → ∀ Y : Finset F, Y.Nonempty → (∀ y ∈ Y, y ∉ Set.range (algebraMap k₁ F)) →
    ∃ z : F, GrdSet (k₁ := k₁) p z ∧ (∀ σ : F ≃ₐ[k₁] F, (∀ y ∈ Y, σ y ∈ Y) → σ z = z) ∧
      (∀ u ∈ pointsBelowGaussRings O z, ∀ u' ∈ pointsBelowGaussRings O z, samePointClass O z u u' → ∀ y ∈ Y, hasSameProjectiveValue O u u' y) ∧
      ∀ W : ValuationSubring F, W.comap (algebraMap k₁ F) = O →
        (∃ y ∈ Y, y ∈ W ∧ ∀ c ∈ O, W.valuation (y - algebraMap k₁ F c) = 1) → GrdGauss O z W

def PointClassEquivalence : Prop :=
  ∀ (k₁ F : Type) [Field k₁] [Field F] [Algebra k₁ F] (p : ℕ) (O : ValuationSubring k₁) (z : F),
    GrdSet (k₁ := k₁) p z →
    (∀ u ∈ pointsBelowGaussRings O z, samePointClass O z u u) ∧
    (∀ u u', samePointClass O z u u' → samePointClass O z u' u) ∧
    (∀ u u' u'', samePointClass O z u u' → samePointClass O z u' u'' → samePointClass O z u u'') ∧
    (∀ u W W', GrdGauss O z W → GrdGauss O z W' → u < W → u < W' → W = W') ∧
    ∀ u ∈ pointsBelowGaussRings O z, {u' | u' ∈ pointsBelowGaussRings O z ∧ samePointClass O z u u'}.Finite

def FiniteFunctionsSeparateConjugates : Prop :=
  ∀ (k₁ F F' : Type) [Field k₁] [Field F] [Algebra k₁ F] [Field F'] [Algebra F F']
    (O : ValuationSubring k₁), FiniteDimensional F F' →
    (∀ σ : F' ≃ₐ[F] F', σ ≠ 1 → ∀ u : ValuationSubring F',
      valuationLiesOverAlong ((algebraMap F F').comp (algebraMap k₁ F)) O u → u.comap σ.toAlgHom.toRingHom ≠ u) →
    ∃ Y₁ : Finset F', ∀ σ : F' ≃ₐ[F] F', σ ≠ 1 → ∀ u : ValuationSubring F',
      valuationLiesOverAlong ((algebraMap F F').comp (algebraMap k₁ F)) O u →
      ∃ y ∈ Y₁, u.valuation y < 1 ∧ u.valuation (σ y - 1) < 1

end G
end PadicSections
