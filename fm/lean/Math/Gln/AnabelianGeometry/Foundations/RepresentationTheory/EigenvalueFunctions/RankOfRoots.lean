import Gln.AnabelianGeometry.Foundations.RepresentationTheory.EigenvalueFunctions.MultisetAdditivity

namespace PadicSections
namespace G
namespace VirtualEigenvalueFunctions₂

open Polynomial PadicSections.G.LambdaSeriesRank

noncomputable section

variable {F : Type} [Field F]

theorem effective_ofMultisetUnits (m : Multiset F) : Eff (ofMultisetUnits m) := by
  induction m using Multiset.induction_on with
  | empty => rw [ofMultisetUnits_zero]; exact groupRing_effective_zero
  | cons b m ih =>
    rw [ofMultisetUnits_cons_dite]
    refine eff_add ?_ ih
    split_ifs
    · exact groupRing_effective_zero
    · exact groupRing_effective_of _

theorem rank_ofMultisetUnits (m : Multiset F) (hm : ∀ x ∈ m, x ≠ 0) :
    rank (ofMultisetUnits m) = (Multiset.card m : ℤ) := by
  induction m using Multiset.induction_on with
  | empty => rw [ofMultisetUnits_zero, groupRing_rank_zero]; simp
  | cons b m ih =>
    rw [ofMultisetUnits_cons_dite, dif_neg (hm b (Multiset.mem_cons_self _ _)), groupRing_rank_add,
      groupRing_rank_of, ih (fun x hx => hm x (Multiset.mem_cons_of_mem hx))]
    simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    ring

theorem eff_dRootsOne (d : ℕ) (a : Fˣ) : Eff (dRootsOne d a) :=
  effective_ofMultisetUnits _

theorem rank_dRootsOne [IsAlgClosed F] (d : ℕ) (hd : 1 ≤ d) (a : Fˣ) :
    rank (dRootsOne d a) = (d : ℤ) := by
  unfold dRootsOne
  rw [rank_ofMultisetUnits, IsAlgClosed.card_roots_eq_natDegree, natDegree_X_pow_sub_C]
  intro x hx h0
  subst h0
  have hne : (X ^ d - C (a : F) : F[X]) ≠ 0 := (monic_X_pow_sub_C (a : F) (by omega)).ne_zero
  rw [mem_roots hne, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, zero_pow (by omega),
    zero_sub, neg_eq_zero] at hx
  exact a.ne_zero hx

def RankAddMonoidHom : MonoidAlgebra ℤ Fˣ →+ ℤ :=
  AddMonoidHom.mk' rank groupRing_rank_add

theorem eff_dRoots (d : ℕ) (s : MonoidAlgebra ℤ Fˣ) (hs : Eff s) :
    Eff (dRoots d s) := by
  unfold dRoots Finsupp.sum
  exact Finset.sum_induction _ Eff (fun _ _ => eff_add) groupRing_effective_zero
    (fun a _ => eff_zsmul (hs a) (eff_dRootsOne d a))

theorem rank_dRoots [IsAlgClosed F] (d : ℕ) (hd : 1 ≤ d) (s : MonoidAlgebra ℤ Fˣ) :
    rank (dRoots d s) = d * rank s := by
  have h1 : rank (dRoots d s) = RankAddMonoidHom (dRoots d s) := rfl
  rw [h1]
  unfold dRoots Finsupp.sum
  rw [map_sum]
  unfold rank Finsupp.sum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  change rank (_ • _) = _
  rw [rank_zsmul, rank_dRootsOne d hd]
  ring

end

end VirtualEigenvalueFunctions₂
end G
end PadicSections
