import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SUnits.OrderVectorSpan

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

theorem sUnitBasisModConstants_proof : SUnitBasisModConstants := by
  intro ka K' _ _ _ _ hF S hS hSPl
  classical
  have : Fintype S := hS.fintype
  set N : Submodule ℤ (S → ℤ) :=
    Submodule.span ℤ (OrderVectorOnPlaces S '' {x | IsUnitOffPlaces (ka := ka) S x}) with hN
  obtain ⟨r, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ S) N
  have hb : ∀ i, ∃ s, IsUnitOffPlaces (ka := ka) S s ∧ OrderVectorOnPlaces S s = (b i : S → ℤ) :=
    fun i => span_orderVector_eq_image hF hSPl (b i).2
  choose u hu hub using hb
  have hoP : ∀ a : Fin r → ℤ,
      OrderVectorOnPlaces S (∏ i, u i ^ a i) = ((∑ i, a i • b i : N) : S → ℤ) := by
    intro a
    funext v
    rw [OrderVectorOnPlaces, order_prod_at_place hF (hSPl v.2) (fun i => (hu i).1) a Finset.univ]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hub i]
    rfl
  refine ⟨r, u, hu, ?_, ?_⟩
  · intro s hs
    have hsN : OrderVectorOnPlaces S s ∈ N := Submodule.subset_span ⟨s, hs, rfl⟩
    have hsum : (∑ i, (b.repr ⟨_, hsN⟩ i) • b i) = ⟨_, hsN⟩ := b.sum_repr _
    have hP := isUnitOffPlaces_prod hu (fun i => b.repr ⟨_, hsN⟩ i) Finset.univ
    have hc := isUnitOffPlaces_mul hs (isUnitOffPlaces_inv hP)
    have hval : ∀ v ∈ PlacesOverSubfield (K := K') ka,
        v.valuation (s * (∏ i, u i ^ (b.repr ⟨_, hsN⟩ i))⁻¹) = 1 := by
      intro v hv
      by_cases hvS : v ∈ S
      · apply placeValuation_val_one hF hv hc.1
        rw [orderAtValuationSubring₂_mul hF hv hs.1 (inv_ne_zero hP.1), orderAtValuationSubring₂_inv hF hv hP.1]
        have h1 := congrFun (hoP (fun i => b.repr ⟨_, hsN⟩ i)) ⟨v, hvS⟩
        rw [hsum] at h1
        change OrderAtValuationSubring₂ v (∏ i, u i ^ (b.repr ⟨_, hsN⟩ i)) = OrderAtValuationSubring₂ v s at h1
        rw [h1]
        ring
      · exact hc.2 v hv hvS
    obtain ⟨z, hz⟩ := constant_of_forall_valuation_eq_one hF hval
    refine ⟨z, fun i => b.repr ⟨_, hsN⟩ i, ?_⟩
    rw [← hz, mul_assoc, inv_mul_cancel₀ hP.1, mul_one]
  · intro z a h
    have hz : z ≠ 0 := by
      rintro rfl
      simp at h
    have h0 : (∑ i, a i • b i) = 0 := by
      apply Subtype.ext
      rw [← hoP a]
      funext v
      have hv := hSPl v.2
      have h2 := orderAtValuationSubring₂_mul hF hv ((map_ne_zero (algebraMap ka K')).2 hz)
        (isUnitOffPlaces_prod hu a Finset.univ).1
      rw [h, orderAtValuationSubring₂_one hF hv, orderAtValuationSubring₂_const hF hv hz, zero_add] at h2
      exact h2.symm
    funext i
    exact Fintype.linearIndependent_iff.1 b.linearIndependent a h0 i

end KummerReductionSourceData
end G
end PadicSections
