import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.FiniteLayerStatements
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ReductionStatements

noncomputable section

namespace PadicSections
namespace G

open B Classical

def ConnectedRelationDisjointFamily : Prop :=
  ∀ (ι α : Type) [Fintype ι] (f : α → ι) (r : α → α → Prop), (∀ a b, r a b → r b a) →
    (∀ a b c, r a b → r b c → r a c) →
    (∀ I : Set ι, I.Nonempty → Iᶜ.Nonempty → ∃ a b, f a ∈ I ∧ f b ∉ I ∧ r a b) →
    ∃ cl : Finset (Finset α), (cl : Set (Finset α)).PairwiseDisjoint id ∧
      (∀ K ∈ cl, ∀ a ∈ K, ∀ b ∈ K, r a b) ∧
      (Fintype.card ι : ℤ) - 1 ≤ ∑ K ∈ cl, ((K.card : ℤ) - 1)

def ClassRelationTransitive : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (O : ValuationSubring k₁) (z : L)
    (ι : Type) (Wv : ι → ValuationSubring L) (Fb : ι → Type) [∀ i, Field (Fb i)]
    [∀ i, Algebra (IsLocalRing.ResidueField O) (Fb i)] (res : ∀ i, Wv i →+* Fb i),
    ∀ P Q R : GrdPt O Fb, GrdSame O z Wv Fb res P Q → GrdSame O z Wv Fb res Q R →
      GrdSame O z Wv Fb res P R

def GoodReductionHasNonconstant : Prop :=
  ∀ (k₁ F : Type) [Field k₁] [Field F] [Algebra k₁ F] (O : ValuationSubring k₁)
    (w : ValuationSubring F) (g : ℤ), grdOneGood (algebraMap k₁ F) O w g →
    ∃ y : F, y ∉ Set.range (algebraMap k₁ F) ∧ y ∈ w ∧
      ∀ c ∈ O, w.valuation (y - algebraMap k₁ F c) = 1

def ReductionGenusIndependent : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (O : ValuationSubring k₁)
    (w : ValuationSubring L) (h : valuationLiesOverAlong (algebraMap k₁ L) O w) (Fb : Type) [Field Fb]
    [Algebra (IsLocalRing.ResidueField O) Fb] (res : w →+* Fb), Function.Surjective res →
    (∀ a, res a = 0 ↔ w.valuation (a : L) < 1) →
    (∀ (c : k₁) (hc : c ∈ O) (h' : algebraMap k₁ L c ∈ w),
      res ⟨_, h'⟩ = algebraMap _ Fb (IsLocalRing.residue O ⟨c, hc⟩)) →
    ∀ g : ℤ, (letI := (grdOneResHom (algebraMap k₁ L) O w h).toAlgebra
      IsGenus (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField w) g) →
    IsGenus (IsLocalRing.ResidueField O) Fb g

def FiniteExtensionIsFunctionField : Prop :=
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A],
    IsFunField k₁ L → ∀ N : IntermediateField L A, FiniteDimensional L N →
    letI := (grdOneIota (k₁ := k₁) N).toAlgebra
    IsFunField k₁ N

def ReductionGenusSumLe : Prop :=
  ∀ (k₁ F : Type) [Field k₁] [Field F] [Algebra k₁ F] (p : ℕ) (O : ValuationSubring k₁) (z₀ : F),
    GrdSet (k₁ := k₁) p z₀ → GrdRankOne O → ∀ gF : ℤ, IsGenus k₁ F gF →
    ∀ (m : ℕ) (w : Fin m → ValuationSubring F), Function.Injective w → ∀ gs : Fin m → ℤ,
      (∀ i, grdOneGood (algebraMap k₁ F) O (w i) (gs i)) → ∑ i, gs i ≤ gF

end G
end PadicSections
