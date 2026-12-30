import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.ReductionToClasses
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.ClassRepresentation

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def PrincipalReductionPointLifting : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    IsClosedEquicharRankOneValuedField E O → ∀ (hall : AllDegOne E F) (G : GoodRed E O F Fb) (_ : G.NoDefect)
    (h : G.DegreeOnePlaceReductionUnique) (l : ℕ), l.Prime → (l : IsLocalRing.ResidueField O) ≠ 0 →
    ∀ D : HDiv E F, D ∈ DegreeZeroDivisors E F → G.redDiv2 h D ∈ Prin (IsLocalRing.ResidueField O) Fb →
      ∃ (g : ℕ) (P Q : Fin g → HPlace E F),
        (∀ i, G.redPt2 h (P i) (hall (P i)) = G.redPt2 h (Q i) (hall (Q i))) ∧
        D + l • ∑ i, (Finsupp.single (P i) (1 : ℤ) - Finsupp.single (Q i) 1) ∈ Prin E F

theorem classLifting_of_pointLifting (hPt : PrincipalReductionPointLifting) : PrincipalReductionClassLifting := by
  intro E _ O F _ _ Fb _ _ hset hall G hnd h l hl hlk D hD hDb
  obtain ⟨g, P, Q, hPQ, hpr⟩ := hPt E O F Fb hset hall G hnd h l hl hlk D hD hDb
  refine ⟨-∑ i, (Finsupp.single (P i) (1 : ℤ) - Finsupp.single (Q i) 1), ?_, ?_⟩
  · rwa [smul_neg, sub_neg_eq_add]
  · have : G.redDiv2 h (-∑ i, (Finsupp.single (P i) (1 : ℤ) - Finsupp.single (Q i) 1)) = 0 := by
      rw [map_neg, map_sum, neg_eq_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_sub, PadicSections.G.V.redDiv_single_of_deg_eq_one G h _ (hall (P i)), PadicSections.G.V.redDiv_single_of_deg_eq_one G h _ (hall (Q i)),
        hPQ i, sub_self]
    rw [this]
    exact (Prin _ Fb).zero_mem

theorem equalChar_lifting_of_point_lifting (hDisc : Api_Disc5G.{0}) (hRU : Api_RedUnit5G.{0})
    (hPt : PrincipalReductionPointLifting) : DivisibleDivisorFunctionLifting :=
  equalChar_lifting_of_class_lifting hDisc hRU (classLifting_of_pointLifting hPt)

end G
end PadicSections
