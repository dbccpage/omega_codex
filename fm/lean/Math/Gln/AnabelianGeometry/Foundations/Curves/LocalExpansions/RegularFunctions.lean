import Gln.AnabelianGeometry.Foundations.Curves.FunctionsOfBoundedDegree.PointDifferenceClass
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.WeilReciprocity.PowerResidues

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂
namespace SubringOrderNonneg

open FunctionFieldLFunctionRoots B

theorem ord_nonneg {k L : Type} [Field k] [Field L] [Algebra k L] (V : HPlace k L) (t y : L) (ht : IsUnif V t)
    (d : ℤ) (hd : V.1.valuation y = V.1.valuation t ^ d) (hy : y ∈ V.1) : 0 ≤ d := by
  by_contra hlt
  push Not at hlt
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero V ht)
  have h1 := zpow_lt_zpow_right_of_lt_one₀ h0 ht.1 hlt
  rw [zpow_zero, ← hd] at h1
  exact (not_le.2 h1) ((V.1.valuation_le_one_iff y).2 hy)

theorem exists_mem_riemannRochSpace_of_regular {ka K k L : Type} [Field ka] [Field K] [Algebra ka K] [Field k] [Field L] [Algebra k L]
    (hL : IsFunField k L) (bl : HPlace k L → HPlace ka K) (zL : HPlace k L) (zK : HPlace ka K)
    (exists_place_above₆ : ∀ x, bl x = zK → x = zL) (hfin : ∀ v, {x | bl x = v}.Finite) (hunif : ∀ V : HPlace k L, ∃ t, IsUnif V t)
    (y : L) (hy : y ∈ zL.1) :
    ∃ (E : HDiv ka K) (E' : HDiv k L), E zK = 0 ∧ (∀ x, E' x = E (bl x)) ∧ y ∈ LSp E' := by
  by_cases hy0 : y = 0
  · exact ⟨0, 0, rfl, fun _ => rfl, hy0 ▸ Submodule.zero_mem _⟩
  set N := dvF k y with hN
  have hdiv : IsDivOf k L y N := isDivOf_functionDivisor_of_ne_zero hL hy0
  let E : HDiv ka K := N.sum fun x n => Finsupp.single (bl x) (max 0 (-n))
  have hEapp : ∀ v, E v = ∑ x ∈ N.support, if bl x = v then max 0 (-N x) else 0 := by
    intro v
    simp only [E, Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have hE0 : ∀ v, 0 ≤ E v := fun v => by
    rw [hEapp]; exact Finset.sum_nonneg fun x _ => by split_ifs <;> simp
  have hge : ∀ x, -N x ≤ E (bl x) := by
    intro x
    by_cases hx : x ∈ N.support
    · rw [hEapp]
      calc -N x ≤ max 0 (-N x) := le_max_right _ _
        _ = if bl x = bl x then max 0 (-N x) else 0 := by simp
        _ ≤ _ := Finset.single_le_sum (f := fun x' => if bl x' = bl x then max 0 (-N x') else 0)
              (fun x' _ => by split_ifs <;> simp) hx
    · rw [Finsupp.notMem_support_iff.1 hx, neg_zero]; exact hE0 _
  have hEz : E zK = 0 := by
    rw [hEapp]
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with h
    · have hx := exists_place_above₆ x h
      obtain ⟨t, ht⟩ := hunif zL
      have := ord_nonneg zL t y ht (N zL) (hdiv zL t ht) hy
      rw [hx]
      omega
    · rfl
  have hsupp : (Function.support fun x => E (bl x)).Finite := by
    refine (E.support.finite_toSet.biUnion fun v _ => hfin v).subset ?_
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe, Finsupp.mem_support_iff]
    exact ⟨bl x, hx, rfl⟩
  let E' : HDiv k L := Finsupp.ofSupportFinite _ hsupp
  have hE' : ∀ x, E' x = E (bl x) := fun x => rfl
  refine ⟨E, E', hEz, hE', HighGenusFunctionPairsProof.mem_riemannRochSpace_of_isDivOf hdiv fun x => ?_⟩
  simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply, hE']
  linarith [hge x]

end SubringOrderNonneg
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
