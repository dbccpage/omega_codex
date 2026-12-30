import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ReductionDefs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Classical

def GaussValuationExtensionsFinite : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (O : ValuationSubring k₁) (z : L),
    GrdSet (k₁ := k₁) p z → {W : ValuationSubring L | GrdGauss O z W}.Finite

def IntegralLatticeFree : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (O : ValuationSubring k₁) (z : L),
    GrdSet (k₁ := k₁) p z → ∀ U : Submodule k₁ L, FiniteDimensional k₁ U →
      (∀ x ∈ U, x ∈ adjoinIntegralClosure (k₁ := k₁) z) →
      ∃ (n : ℕ) (y : Fin n → L), (∀ i, y i ∈ U ∧ y i ∈ gaussIntegralFunctions O z) ∧ LinearIndependent k₁ y ∧
        ∀ x ∈ U, x ∈ gaussIntegralFunctions O z → ∃ c : Fin n → k₁, (∀ i, c i ∈ O) ∧ x = ∑ i, c i • y i

def GenusLowerBoundFromReductions : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (O : ValuationSubring k₁) (z : L),
    GrdSet (k₁ := k₁) p z →
    ∀ (ι : Type) [Fintype ι] (Wv : ι → ValuationSubring L) (Fb : ι → Type) [∀ i, Field (Fb i)]
      [∀ i, Algebra (IsLocalRing.ResidueField O) (Fb i)] (res : ∀ i, Wv i →+* Fb i),
      GrdData O z Wv Fb res →
    ∀ (g : ℤ), IsGenus k₁ L g → ∀ gv : ι → ℤ, (∀ i, IsGenus (IsLocalRing.ResidueField O) (Fb i) (gv i)) →
    ∀ cl : Finset (Finset (GrdPt O Fb)), (cl : Set (Finset (GrdPt O Fb))).PairwiseDisjoint id →
      (∀ K ∈ cl, ∀ P ∈ K, ∀ Q ∈ K, GrdSame O z Wv Fb res P Q) →
      ∑ i, gv i + ∑ K ∈ cl, ((K.card : ℤ) - 1) - Fintype.card ι + 1 ≤ g

def GrdRankOne {k₁ : Type} [Field k₁] (O : ValuationSubring k₁) : Prop :=
  O ≠ ⊤ ∧ ∀ x : O, x ≠ 0 → ∀ y ∈ IsLocalRing.maximalIdeal O, ∃ n : ℕ, y ^ n ∈ Ideal.span {x}

def ReductionGraphConnected : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (O : ValuationSubring k₁) (z : L),
    GrdSet (k₁ := k₁) p z → GrdRankOne O →
    ∀ (ι : Type) [Fintype ι] (Wv : ι → ValuationSubring L) (Fb : ι → Type) [∀ i, Field (Fb i)]
      [∀ i, Algebra (IsLocalRing.ResidueField O) (Fb i)] (res : ∀ i, Wv i →+* Fb i),
      GrdData O z Wv Fb res →
    ∀ I : Set ι, I.Nonempty → Iᶜ.Nonempty →
      ∃ P Q : GrdPt O Fb, P.1 ∈ I ∧ Q.1 ∉ I ∧ GrdSame O z Wv Fb res P Q

def GrdOneVal {k₁ : Type} [Field k₁] (O : ValuationSubring k₁) {L : Type} [Field L] [Algebra k₁ L] {ι : Type}
    (Wv : ι → ValuationSubring L) (Fb : ι → Type) [∀ i, Field (Fb i)]
    [∀ i, Algebra (IsLocalRing.ResidueField O) (Fb i)] (res : ∀ i, Wv i →+* Fb i)
    (P Q : GrdPt O Fb) (y : L) : Prop :=
  (∃ c, GrdAt O Wv Fb res P.1 P.2 y c ∧ GrdAt O Wv Fb res Q.1 Q.2 y c) ∨
    (GrdAt O Wv Fb res P.1 P.2 y⁻¹ 0 ∧ GrdAt O Wv Fb res Q.1 Q.2 y⁻¹ 0)

def ExistsSeparatingFunction : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (O : ValuationSubring k₁) (z₀ : L),
    GrdSet (k₁ := k₁) p z₀ → ∀ Y : Finset L, (∀ y ∈ Y, y ∉ Set.range (algebraMap k₁ L)) →
    ∃ z : L, GrdSet (k₁ := k₁) p z ∧ (∀ σ : L ≃ₐ[k₁] L, (∀ y ∈ Y, σ y ∈ Y) → σ z = z) ∧
      (∀ (ι : Type) [Fintype ι] (Wv : ι → ValuationSubring L) (Fb : ι → Type)
        [∀ i, Field (Fb i)] [∀ i, Algebra (IsLocalRing.ResidueField O) (Fb i)]
        (res : ∀ i, Wv i →+* Fb i), GrdData O z Wv Fb res →
        ∀ P Q : GrdPt O Fb, GrdSame O z Wv Fb res P Q → ∀ y ∈ Y, GrdOneVal O Wv Fb res P Q y) ∧
      ∀ W : ValuationSubring L, W.comap (algebraMap k₁ L) = O →
        (∃ y ∈ Y, y ∈ W ∧ ∀ c ∈ O, W.valuation (y - algebraMap k₁ L c) = 1) → GrdGauss O z W

def ExistsGaussReductionData : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (O : ValuationSubring k₁) (z : L),
    GrdSet (k₁ := k₁) p z →
    ∃ (ι : Type) (_ : Fintype ι) (Wv : ι → ValuationSubring L) (Fb : ι → Type)
      (_ : ∀ i, Field (Fb i)) (_ : ∀ i, Algebra (IsLocalRing.ResidueField O) (Fb i))
      (res : ∀ i, Wv i →+* Fb i), GrdData O z Wv Fb res ∧ ∃ hz : ∀ i, z ∈ Wv i,
        ∑ i, Module.finrank (IntermediateField.adjoin (IsLocalRing.ResidueField O)
          {res i ⟨z, hz i⟩}) (Fb i) ≤ Module.finrank (IntermediateField.adjoin k₁ {z}) L

end G
end PadicSections
