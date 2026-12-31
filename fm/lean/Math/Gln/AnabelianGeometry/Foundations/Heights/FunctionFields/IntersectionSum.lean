import Gln.AnabelianGeometry.Foundations.Heights.FunctionFields.Divisor

namespace PadicSections
namespace G
namespace Sa

open B Classical

noncomputable section

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem placeOrder_eq_zero_of_notMem_support (V : HPlace k F) (f : F) (hV : V ∉ (ChosenPrincipalDivisor (k := k) f).support) :
    placeOrder₅ k V f = 0 := by
  rw [placeOrder_eq_chosenPrincipalDivisor]; simpa using hV

theorem deg_eq_sum_support₂ (hdeg : ∀ V : HPlace k F, V.deg = 1) (D : HDiv k F) :
    D.deg = ∑ V ∈ D.support, D V := by
  unfold HDiv.deg Finsupp.sum
  simp [hdeg]

theorem height_eq_sum_of_support_subset (f : F) (S : Finset (HPlace k F)) (hS : (ChosenPrincipalDivisor (k := k) f).support ⊆ S) :
    ht k f = - ∑ V ∈ S, min (placeOrder₅ k V f) 0 := by
  unfold ht
  rw [finsum_eq_sum_of_support_subset _ (s := S), ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun V _ => ?_
    omega
  · intro V hV
    by_contra hn
    have := placeOrder_eq_zero_of_notMem_support V f (fun h => hn (hS h))
    simp [this] at hV

theorem finite_support_localIntersection (u w : F) : {V : HPlace k F | localIntersectionOrder k V u w ≠ 0}.Finite := by
  refine ((ChosenPrincipalDivisor (k := k) (u - w)).support ∪ (ChosenPrincipalDivisor (k := k) u).support ∪
    (ChosenPrincipalDivisor (k := k) w).support).finite_toSet.subset fun V hV => ?_
  by_contra hn
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or] at hn
  apply hV
  unfold localIntersectionOrder
  rw [placeOrder_eq_zero_of_notMem_support V _ hn.1.1, placeOrder_eq_zero_of_notMem_support V _ hn.1.2, placeOrder_eq_zero_of_notMem_support V _ hn.2]
  simp

theorem finsum_localIntersection_eq_height_add (hd : ∀ f : F, f ≠ 0 → ∃ D, IsDivOf k F f D)
    (hdeg : ∀ V : HPlace k F, V.deg = 1) (hP : ∀ D ∈ Prin k F, D.deg = 0) {u w : F} (huw : u ≠ w) :
    ∑ᶠ V, localIntersectionOrder k V u w = ht k u + ht k w := by
  set S := (ChosenPrincipalDivisor (k := k) (u - w)).support ∪ (ChosenPrincipalDivisor (k := k) u).support ∪
    (ChosenPrincipalDivisor (k := k) w).support with hSdef
  have s1 : (ChosenPrincipalDivisor (k := k) (u - w)).support ⊆ S := fun x hx => by
    rw [hSdef]; simp [hx]
  have s2 : (ChosenPrincipalDivisor (k := k) u).support ⊆ S := fun x hx => by
    rw [hSdef]; simp [hx]
  have s3 : (ChosenPrincipalDivisor (k := k) w).support ⊆ S := fun x hx => by
    rw [hSdef]; simp [hx]
  rw [height_eq_sum_of_support_subset u S s2, height_eq_sum_of_support_subset w S s3]
  rw [finsum_eq_sum_of_support_subset _ (s := S)]
  · unfold localIntersectionOrder
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have hs : u - w ≠ 0 := sub_ne_zero.2 huw
    have h0 : ∑ V ∈ S, placeOrder₅ k V (u - w) = 0 := by
      have hpr : ChosenPrincipalDivisor (k := k) (u - w) ∈ Prin k F := ⟨u - w, hs, isDivOf_chosenPrincipalDivisor hd hs⟩
      have e := hP _ hpr
      rw [deg_eq_sum_support₂ hdeg] at e
      rw [← e]
      symm
      rw [Finset.sum_subset s1]
      · exact Finset.sum_congr rfl fun V _ => (placeOrder_eq_chosenPrincipalDivisor V _).symm
      · intro V _ hV
        simpa using hV
    rw [h0]
    ring
  · intro V hV
    have hV' : localIntersectionOrder k V u w ≠ 0 := hV
    by_contra hn
    simp only [hSdef, Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or] at hn
    apply hV'
    unfold localIntersectionOrder
    rw [placeOrder_eq_zero_of_notMem_support V _ hn.1.1, placeOrder_eq_zero_of_notMem_support V _ hn.1.2, placeOrder_eq_zero_of_notMem_support V _ hn.2]
    simp

end

end Sa
end G
end PadicSections
