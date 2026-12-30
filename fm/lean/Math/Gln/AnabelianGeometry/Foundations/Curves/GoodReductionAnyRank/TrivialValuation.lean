import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldIsomorphism.GoodReduction
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionAnyRank.Statements

noncomputable section

namespace PadicSections
namespace G

open B

private theorem isUnit_of_ne_zero_top_valuationSubring {K : Type} [Field K] (a : (⊤ : ValuationSubring K)) (h : a ≠ 0) :
    IsUnit a :=
  isUnit_iff_exists_inv.2 ⟨⟨(a : K)⁻¹, ValuationSubring.mem_top _⟩,
    Subtype.ext (mul_inv_cancel₀ fun h0 => h (Subtype.ext h0))⟩

private theorem mem_maximalIdeal_top_valuationSubring_iff {K : Type} [Field K] (a : (⊤ : ValuationSubring K)) :
    a ∈ IsLocalRing.maximalIdeal (⊤ : ValuationSubring K) ↔ a = 0 := by
  constructor
  · intro h
    by_contra h0
    exact (IsLocalRing.mem_maximalIdeal a).1 h (isUnit_of_ne_zero_top_valuationSubring a h0)
  · rintro rfl; exact Ideal.zero_mem _

def TopValuationSubringResidueEquiv (K : Type) [Field K] : IsLocalRing.ResidueField (⊤ : ValuationSubring K) ≃+* K :=
  (RingEquiv.ofBijective (IsLocalRing.residue (⊤ : ValuationSubring K))
    ⟨(injective_iff_map_eq_zero _).2 fun a ha =>
      (mem_maximalIdeal_top_valuationSubring_iff a).1 ((IsLocalRing.residue_eq_zero_iff a).1 ha),
     IsLocalRing.residue_surjective⟩).symm.trans
  (RingEquiv.ofBijective (⊤ : ValuationSubring K).subtype
    ⟨Subtype.val_injective, fun c => ⟨⟨c, ValuationSubring.mem_top _⟩, rfl⟩⟩)

theorem topValuationSubringResidueEquiv_res (K : Type) [Field K] (a : (⊤ : ValuationSubring K)) :
    TopValuationSubringResidueEquiv K (IsLocalRing.residue _ a) = a := by
  unfold TopValuationSubringResidueEquiv
  rw [RingEquiv.trans_apply]
  have : (RingEquiv.ofBijective (IsLocalRing.residue (⊤ : ValuationSubring K))
    ⟨(injective_iff_map_eq_zero _).2 fun a ha =>
      (mem_maximalIdeal_top_valuationSubring_iff a).1 ((IsLocalRing.residue_eq_zero_iff a).1 ha),
     IsLocalRing.residue_surjective⟩).symm (IsLocalRing.residue _ a) = a :=
    (RingEquiv.ofBijective _ _).symm_apply_apply a
  rw [this]; rfl

theorem goodReductionTrivialValuation_holds : GoodReductionTrivialValuation := by
  intro l n g k₁ L A _ _ _ _ _ _ S hC
  refine constantFieldChange_tail (O := ⊤) ⊤
    (fun c => ⟨fun _ => ValuationSubring.mem_top _, fun _ => ValuationSubring.mem_top _⟩) (fun φ _ _ => ?_)
    (TopValuationSubringResidueEquiv k₁) S hC (⊤ : ValuationSubring (twT k₁ L A l (Set.range S))).subtype
    (fun y => ⟨⟨y, ValuationSubring.mem_top _⟩, rfl⟩) ?_ ?_ (fun x h => ⟨x, rfl⟩)
    (fun y => ⟨y, ValuationSubring.mem_top _, rfl⟩) (ContinuousMulEquiv.refl _) (fun σ a h => rfl)
    (fun i Wp hWp => ⟨Wp, hWp, by
      rw [show ((ContinuousMulEquiv.refl (towerGaloisGroup₂ k₁ L A l (Set.range S))).toMulEquiv.toMonoidHom :
        towerGaloisGroup₂ k₁ L A l (Set.range S) →* towerGaloisGroup₂ k₁ L A l (Set.range S)) = MonoidHom.id _ from rfl,
        Subgroup.map_id]⟩)
  · ext x; exact ⟨fun _ => ValuationSubring.mem_top _, fun _ => ValuationSubring.mem_top _⟩
  · intro a
    rw [← ValuationSubring.valuation_lt_one_iff, mem_maximalIdeal_top_valuationSubring_iff]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  · intro c hc h
    rw [topValuationSubringResidueEquiv_res]; rfl

end G
end PadicSections
