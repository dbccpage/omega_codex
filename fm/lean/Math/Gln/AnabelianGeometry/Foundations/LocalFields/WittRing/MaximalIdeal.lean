import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.TeichmullerIndependence
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.RootOfUnityRing

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime]

theorem exists_generator_isPrimitiveRoot_algebraMap (k : Type) [Field k] [Finite k] :
    ∃ g : k, IsPrimitiveRoot (algebraMap k (AlgebraicClosure k) g) (Nat.card k - 1) := by
  have : Fintype k := Fintype.ofFinite k
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
  have ho : orderOf g = Nat.card k - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units]
  have h1 : IsPrimitiveRoot (g : k) (Nat.card k - 1) := by
    rw [← ho]
    exact IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.orderOf g)
  exact ⟨_, h1.map_of_injective (algebraMap k (AlgebraicClosure k)).injective⟩

theorem wittRing_norm_le_one_and_isUnit_or_dvd (k : Type) [Field k] [Finite k] [CharP k p] (om : TeichmullerMapData k p) :
    (∀ x ∈ TeichmullerWittSubring k om (Nat.card k), ‖x‖ ≤ 1) ∧ ¬ IsUnit (p : TeichmullerWittSubring k om (Nat.card k)) ∧
    ∀ x : TeichmullerWittSubring k om (Nat.card k), IsUnit x ∨ (p : TeichmullerWittSubring k om (Nat.card k)) ∣ x := by
  obtain ⟨n, hn, hc⟩ := exists_natCard_eq_prime_pow (p := p) k
  obtain ⟨θ, hθ⟩ := exists_isPrimitiveRoot_card_sub_one k
  have hq := two_le_natCard_finiteField k
  have hζ := (isPrimitiveRoot_teichmullerMap om hθ).pow_eq_one
  rw [wittRing_eq_closure_teichmuller_primitiveRoot k om hθ]
  refine ⟨fun x hx => norm_le_one_of_mem_padicIntAdjoin _ _ (by omega) hζ x hx, not_isUnit_prime_padicIntAdjoin _ _ (by omega) hζ, ?_⟩
  rw [hc] at hζ
  exact padicIntAdjoin_isUnit_or_prime_dvd _ n hn hζ

theorem teichmuller_mem_wittRing_card (k : Type) [Field k] [Finite k] (om : TeichmullerMapData k p) (a : k) :
    om.om (algebraMap k (AlgebraicClosure k) a) ∈ TeichmullerWittSubring k om (Nat.card k) := by
  have : Fintype k := Fintype.ofFinite k
  refine Subring.subset_closure (Or.inr ⟨_, ?_, rfl⟩)
  show (algebraMap k (AlgebraicClosure k) a) ^ Nat.card k = _
  rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]

theorem isMaximal_span_prime_wittRing (k : Type) [Field k] [Finite k] [CharP k p] (om : TeichmullerMapData k p) :
    (Ideal.span {(p : TeichmullerWittSubring k om (Nat.card k))}).IsMaximal := by
  obtain ⟨-, hnp, hloc⟩ := wittRing_norm_le_one_and_isUnit_or_dvd k om
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => hnp ?_, fun J x hIJ hx hxJ => ?_⟩
  · rw [Ideal.mem_span_singleton] at h
    exact isUnit_of_dvd_one h
  · rcases hloc x with h | h
    · have := J.mul_mem_left (h.unit⁻¹ : (TeichmullerWittSubring k om (Nat.card k))ˣ) hxJ
      rwa [IsUnit.val_inv_mul] at this
    · exact (hx (Ideal.mem_span_singleton.mpr h)).elim

end Hzk
end G
end PadicSections
