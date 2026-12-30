import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.Lemmas

noncomputable section

namespace PadicSections
namespace G
namespace K

open PadicSections.K

open B V

section
variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

def ReducedRiemannRochSpan (G : GoodRed E O F Fb) (V : HPlace E F) (N : ℕ) :
    Submodule (IsLocalRing.ResidueField O) Fb :=
  ReductionSpan G (LSp (PlaceMultipleDivisor₂ V N))

def RPlaceK_IsMinG (G : GoodRed E O F Fb) (V : HPlace E F) (N : ℕ)
    (X : HDiv (IsLocalRing.ResidueField O) Fb) : Prop :=
  (∀ W, 0 ≤ X W) ∧ ReducedRiemannRochSpan G V N ≤ LSp X ∧
    ∀ W ∈ X.support, ¬ (ReducedRiemannRochSpan G V N ≤ LSp (X - Finsupp.single W 1))

end

section
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem divisor_deg_eq_sum_of_deg_eq_one (h1 : ∀ W : HPlace K L, W.deg = 1) (X : HDiv K L) :
    HDiv.deg X = X.sum fun _ n => n := by
  unfold HDiv.deg
  apply Finsupp.sum_congr
  intro W _
  rw [h1 W]; simp

theorem RPlaceK_singleG (h1 : ∀ W : HPlace K L, W.deg = 1) (c : HDiv K L)
    (hc : ∀ W, 0 ≤ c W) (hd : HDiv.deg c = 1) : ∃ W0, c = Finsupp.single W0 1 := by
  classical
  rw [divisor_deg_eq_sum_of_deg_eq_one h1] at hd
  have hne : c.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [Finsupp.sum, h0, Finset.sum_empty] at hd
    exact absurd hd (by norm_num)
  obtain ⟨W0, hW0⟩ := hne
  refine ⟨W0, ?_⟩
  rw [Finsupp.sum, ← Finset.add_sum_erase _ _ hW0] at hd
  have hrest : 0 ≤ ∑ x ∈ c.support.erase W0, c x := Finset.sum_nonneg fun x _ => hc x
  have hpos : c W0 ≠ 0 := Finsupp.mem_support_iff.1 hW0
  have h0 : c W0 = 1 := by have := hc W0; omega
  have hz : ∑ x ∈ c.support.erase W0, c x = 0 := by omega
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hc x)).1 hz
  ext W
  by_cases hW : W = W0
  · subst hW; rw [h0, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne hW]
    by_cases hs : W ∈ c.support
    · exact hall W (Finset.mem_erase.2 ⟨hW, hs⟩)
    · exact Finsupp.notMem_support_iff.1 hs

end

def RPlaceK_ExistG : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O → ∀ G : GoodRed E O F Fb, G.NoDefect → ∀ (V : HPlace E F) (N : ℕ), ∃ X, RPlaceK_IsMinG G V N X

def MinimalDivisorIsPoleDivisor : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O → ∀ G : GoodRed E O F Fb, G.NoDefect → ∀ (V : HPlace E F) (N : ℕ) (X : HDiv (IsLocalRing.ResidueField O) Fb), RPlaceK_IsMinG G V N X →
    ∃ f ∈ LSp (PlaceMultipleDivisor₂ V N), f ∈ G.A ∧ ∃ Dr, IsDivOf (IsLocalRing.ResidueField O) Fb (G.red f) Dr ∧
      ∀ W, (W ∈ X.support → Dr W = -X W) ∧ 0 ≤ X W + Dr W

def MinimalDivisorDegreeUpperBound : Prop := RCore0_DegDrop.{0} → PadicSections.O.PoleDegreeEqFieldDegree.{0} →
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O → ∀ G : GoodRed E O F Fb, G.NoDefect → ∀ (V : HPlace E F) (N : ℕ) (X : HDiv (IsLocalRing.ResidueField O) Fb), RPlaceK_IsMinG G V N X →
    HDiv.deg X ≤ N

def MinimalDivisorDegreeLowerBound : Prop := RCore0_DimRed.{0} →
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O → ∀ G : GoodRed E O F Fb, G.NoDefect → ∀ (V : HPlace E F) (N : ℕ) (X : HDiv (IsLocalRing.ResidueField O) Fb), RPlaceK_IsMinG G V N X →
    3 * G.genus + 1 ≤ (N : ℤ) → (N : ℤ) ≤ HDiv.deg X

def MinimalDivisorAdditivity : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O → ∀ G : GoodRed E O F Fb, G.NoDefect → ∀ (V : HPlace E F) (N M : ℕ) (X Y Z : HDiv (IsLocalRing.ResidueField O) Fb),
    RPlaceK_IsMinG G V N X → RPlaceK_IsMinG G V M Y → RPlaceK_IsMinG G V (N + M) Z →
    HDiv.deg X = N → HDiv.deg Y = M → HDiv.deg Z = (N + M : ℕ) → Z = X + Y

end K
end G
end PadicSections
