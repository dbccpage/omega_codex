import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.IntegralClosureAction
import Gln.AnabelianGeometry.Foundations.Curves.DivisorNorm.OrdersAsMultiplicities

namespace PadicSections
namespace G

open PadicSections.H PadicSections.B IsDedekindDomain

theorem perfectField_residueField_of_constants {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k]
    (V : HPlace k L)
    (hres : ∀ a : L, V.1.valuation a ≤ 1 → ∃ c : k, V.1.valuation (a - algebraMap k L c) < 1) :
    PerfectField (IsLocalRing.maximalIdeal V.1).ResidueField := by
  set p := IsLocalRing.maximalIdeal V.1
  let g : k →+* V.1 := (algebraMap k L).codRestrict V.1 V.2.1
  let f : k →+* p.ResidueField := (algebraMap V.1 p.ResidueField).comp g
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨a, rfl⟩ := p.algebraMap_residueField_surjective x
    obtain ⟨c, hc⟩ := hres (a : L) ((V.1.valuation_le_one_iff _).2 a.2)
    refine ⟨c, ?_⟩
    change algebraMap V.1 p.ResidueField (g c) = _
    rw [← sub_eq_zero, ← map_sub, Ideal.algebraMap_residueField_eq_zero]
    have : (a - g c : V.1) ∈ IsLocalRing.maximalIdeal V.1 :=
      (ValuationSubring.valuation_lt_one_iff V.1 (a - g c)).2 hc
    rw [← neg_sub]
    exact p.neg_mem_iff.2 this
  have e : k ≃+* p.ResidueField := RingEquiv.ofBijective f ⟨f.injective, hf⟩
  have : IsAlgClosed p.ResidueField := IsAlgClosed.of_ringEquiv k _ e
  infer_instance

section

variable {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L] [Algebra k M]
  [Algebra L M] [IsScalarTower k L M] [FiniteDimensional L M] [IsGalois L M]
  (V : HPlace k L) [Algebra V.1 M] [IsScalarTower V.1 L M] [IsDiscreteValuationRing V.1]

set_option linter.unusedSectionVars false

attribute [local instance] isDedekindDomain_integralClosure_place₂ isFractionRing_integralClosure_place₂ galoisActionIntegralClosure finite_integralClosure_place₃ isTorsionFree_integralClosure_place

theorem smulDistribClass_galois_integralClosure : SMulDistribClass (M ≃ₐ[L] M) (integralClosure V.1 M) M := by
  unfold galoisActionIntegralClosure; infer_instance

attribute [local instance] smulDistribClass_galois_integralClosure

theorem isGaloisGroup_integralClosure_place : IsGaloisGroup (M ≃ₐ[L] M) V.1 (integralClosure V.1 M) :=
  IsGaloisGroup.of_isFractionRing _ _ _ L M

attribute [local instance] isGaloisGroup_integralClosure_place

theorem card_inertia_eq_ramificationIdx_place [PerfectField (IsLocalRing.maximalIdeal V.1).ResidueField]
    (Q : HPlace k M) (hQ : LNormA_res (F' := L) Q = V) :
    Nat.card ((HeightOnePrimeOfPlaceAbove₂ V Q hQ).asIdeal.inertia (M ≃ₐ[L] M)) =
      (HeightOnePrimeOfPlaceAbove₂ V Q hQ).asIdeal.ramificationIdx V.1 := by
  have := LNormC_liesOver (O := V.1) (HeightOnePrimeOfPlaceAbove₂ V Q hQ)
  rw [Ideal.card_inertia_eq_ramificationIdxIn (IsLocalRing.maximalIdeal V.1)]
  exact Ideal.ramificationIdxIn_eq_ramificationIdx _ _ (M ≃ₐ[L] M)

end

end G
end PadicSections
