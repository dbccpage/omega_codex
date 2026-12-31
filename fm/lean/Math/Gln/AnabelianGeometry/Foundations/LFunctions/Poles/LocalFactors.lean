import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.Poles.Statement
import Gln.AnabelianGeometry.Foundations.LFunctions.SquareCongruence.RootPowerSums
import Gln.AnabelianGeometry.Foundations.LFunctions.SquareCongruence.SL2Traces
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.Kolchin.Main
import Gln.AnabelianGeometry.Foundations.Curves.DivisorFiniteness.PlacesOfGivenDegree

noncomputable section

open scoped Classical
open Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem psAdd {F : Type} [CommRing F] (A B : Multiset F) (m : ℕ) : ps (A + B) m = ps A m + ps B m := by
  simp [ps, Multiset.map_add, Multiset.sum_add]

theorem poleLoc_holds : PoleLoc := by
  intro l _ ka K _ _ _ _ hFun pi E _ _ j W s hs2 f T ch hd
  have hFin : DivisorPlaceFiniteness ka K := FunctionFieldLFunctionRoots.functionFieldDivisorFiniteness_holds ka K hFun
  choose bx hbx0 hbx using fun x : B.HPlace ka K => exists_normalisedTrace_pow_eq_pow_add_inv_pow TrPow_holds j W s hs2 (frX x)
  have hcx : ∀ x : B.HPlace ka K, (ch (piE pi (Finsupp.single x 1)) : EllAdicAlgClosure l) ≠ 0 := fun x => Units.ne_zero _
  have hy1 : ∀ x, y0 j W s (frX x) = bx x + (bx x)⁻¹ := by
    intro x; have := hbx x 1; simpa using this
  refine ⟨∑ x ∈ T, (nthRoots x.deg ((ch (piE pi (Finsupp.single x 1)) : EllAdicAlgClosure l) * bx x) +
      nthRoots x.deg ((ch (piE pi (Finsupp.single x 1)) : EllAdicAlgClosure l) * (bx x)⁻¹)), ?_, ?_⟩
  · intro b hb
    obtain ⟨x, hxT, hbx'⟩ := Multiset.mem_sum.1 hb
    rcases Multiset.mem_add.1 hbx' with h | h
    · obtain ⟨e, hne⟩ := pow_eq_and_ne_zero_of_mem_nthRoots _ _ _ (mul_ne_zero (hcx x) (hbx0 x)) h
      refine ⟨hne, x, hxT, ?_⟩
      unfold twistedFrobeniusCharpolyEval; rw [e, hy1]
      linear_combination (-((ch (piE pi (Finsupp.single x 1)) : EllAdicAlgClosure l)) ^ 2) * mul_inv_cancel₀ (hbx0 x)
    · obtain ⟨e, hne⟩ := pow_eq_and_ne_zero_of_mem_nthRoots _ _ _ (mul_ne_zero (hcx x) (inv_ne_zero (hbx0 x))) h
      refine ⟨hne, x, hxT, ?_⟩
      unfold twistedFrobeniusCharpolyEval; rw [e, hy1]
      linear_combination (-((ch (piE pi (Finsupp.single x 1)) : EllAdicAlgClosure l)) ^ 2) * mul_inv_cancel₀ (hbx0 x)
  · intro m hm
    set g : B.HPlace ka K → EllAdicAlgClosure l := fun x => (x.deg : EllAdicAlgClosure l) *
      (ch (piE pi (Finsupp.single x 1)) : EllAdicAlgClosure l) ^ (m / x.deg) * y0 j W s (frX x ^ (m / x.deg)) with hg
    have hloc : ∀ x : B.HPlace ka K, ps (nthRoots x.deg ((ch (piE pi (Finsupp.single x 1)) : EllAdicAlgClosure l) * bx x) +
        nthRoots x.deg ((ch (piE pi (Finsupp.single x 1)) : EllAdicAlgClosure l) * (bx x)⁻¹)) m =
        if x.deg ∣ m then g x else 0 := by
      intro x
      rw [psAdd, powerSum_nthRoots₂, powerSum_nthRoots₂]
      split_ifs
      · rw [hg]; simp only; rw [hbx x]; ring
      · simp
    obtain ⟨C, hC⟩ := hFin.2.2
    have hdiv : {x : B.HPlace ka K | x.deg ∣ m}.Finite := by
      have hsub : {x : B.HPlace ka K | x.deg ∣ m} ⊆ ⋃ n ∈ Nat.divisors m, {x | x.deg = n} := by
        intro x hx
        simp only [Set.mem_iUnion]
        exact ⟨x.deg, Nat.mem_divisors.2 ⟨hx, by omega⟩, rfl⟩
      exact ((Nat.divisors m).finite_toSet.biUnion fun n _ => (hC n).1).subset hsub
    have hS1 : {x : B.HPlace ka K | x ∉ f ∧ x.deg ∣ m}.Finite := hdiv.subset fun x hx => hx.2
    have hS2 : {x : B.HPlace ka K | x ∉ f ∪ T ∧ x.deg ∣ m}.Finite := hdiv.subset fun x hx => hx.2
    have ef : tS pi f (y0 j W s) ch m = ∑ x ∈ hS1.toFinset, g x := by
      unfold tS; rw [← finsum_mem_eq_finite_toFinset_sum _ hS1]; rfl
    have efT : tS pi (f ∪ T) (y0 j W s) ch m = ∑ x ∈ hS2.toFinset, g x := by
      unfold tS; rw [← finsum_mem_eq_finite_toFinset_sum _ hS2]; rfl
    have hsplit : hS1.toFinset = hS2.toFinset ∪ T.filter (fun x => x.deg ∣ m) := by
      ext x
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hxf, hxm⟩
        by_cases hxT : x ∈ T
        · exact Or.inr ⟨hxT, hxm⟩
        · exact Or.inl ⟨fun h' => h'.elim hxf hxT, hxm⟩
      · rintro (⟨hx, hxm⟩ | ⟨hxT, hxm⟩)
        · exact ⟨fun h' => hx (Or.inl h'), hxm⟩
        · exact ⟨fun h' => Finset.disjoint_left.1 hd h' hxT, hxm⟩
    have hdisj : Disjoint hS2.toFinset (T.filter (fun x => x.deg ∣ m)) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      rw [Set.Finite.mem_toFinset] at h1
      exact h1.1 (Finset.mem_union_right _ (Finset.mem_filter.1 h2).1)
    rw [ef, efT, hsplit, Finset.sum_union hdisj, powerSum_finset_sum, Finset.sum_filter]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [hloc]

end FunctionFieldLFunctionRoots
end G
end PadicSections
