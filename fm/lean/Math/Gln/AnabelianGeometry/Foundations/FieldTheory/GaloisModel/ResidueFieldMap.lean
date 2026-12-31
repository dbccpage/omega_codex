import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisModel.ResidueField
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisModel.CuspPolynomial

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem exists_residueField_hom_range_eq (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (hR1 : R1) (κ : ℕ)
    [IsLocalRing (Wkk X om (κ + 1))] {E : Type} [Field E] [Algebra X.k E]
    (r : Wkk X om (κ + 1) →+* E) (hp : r (Ideal.Quotient.mk _ (p : WittRingOfSource X om)) = 0)
    (hom : ∀ (w : WittRingOfSource X om) (a : X.k), (w : PadicAlgCl p) = om.om (algebraMap X.k (AlgebraicClosure X.k) a) →
      r (Ideal.Quotient.mk _ w) = algebraMap X.k E a) :
    ∃ rb : IsLocalRing.ResidueField (Wkk X om (κ + 1)) →+* E,
      (∀ c, rb (IsLocalRing.residue _ c) = r c) ∧ Set.range rb = Set.range (algebraMap X.k E) := by
  have H : IsLocalRing.maximalIdeal (Wkk X om (κ + 1)) ≤ RingHom.ker r := by
    rw [maximalIdeal_truncatedWitt_eq_span_p X hX om hR1 κ, Ideal.span_le, Set.singleton_subset_iff]
    exact hp
  let rb : IsLocalRing.ResidueField (Wkk X om (κ + 1)) →+* E := Ideal.Quotient.lift _ r H
  have hrb : ∀ c, rb (IsLocalRing.residue _ c) = r c := fun c => rfl
  refine ⟨rb, hrb, ?_⟩
  haveI : Finite X.k := hX.1
  obtain ⟨eq⟩ := nonempty_residueField_truncatedWitt_equiv X hX om hR1 κ
  haveI : Finite (IsLocalRing.ResidueField (Wkk X om (κ + 1))) := Finite.of_equiv _ eq.symm.toEquiv
  have hsub : Set.range (algebraMap X.k E) ⊆ Set.range rb := by
    rintro _ ⟨a, rfl⟩
    exact ⟨IsLocalRing.residue _ (Ideal.Quotient.mk _ (TeichmullerLiftWitt X hX om a)),
      by rw [hrb]; exact hom _ a rfl⟩
  refine (Set.eq_of_subset_of_ncard_le hsub ?_ (Set.finite_range _)).symm
  rw [Set.ncard_range_of_injective rb.injective,
    Set.ncard_range_of_injective (algebraMap X.k E).injective]
  exact (Nat.card_congr eq.toEquiv).le

end Hzk
end G
end PadicSections
