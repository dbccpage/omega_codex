import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.WordOperators.SourceDigitWords
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.TeichmullerDigitTwist

noncomputable section

namespace PadicSections
namespace G
namespace WordOperatorStatements

open KummerReductionSourceData HE DigitBackgroundSet

theorem hSrcTw_holds : HSrcTw := by
  intro p _ K _ X hX om Md h1 h3 n d hn hd κ hκ u hu m' hm' hst
  have hq2 : 2 < qq X := PadicSections.G.WittIntegralReciprocalRoots.q_gt_two p X hX
  have : Finite X.k := hX.1
  have hlen : u.length = n := by
    have := congrArg List.length hu
    simpa [HasSourceDigitLetters, uW] using this
  have : NeZero (qq X ^ n - 1) := ⟨by
    have := Nat.one_lt_pow (show n ≠ 0 by omega) (show 1 < qq X by omega)
    omega⟩
  have hxu : xu X u = fun idx => (xa X n (aOf X n d) idx).val := by
    funext idx
    unfold xu
    have hg : ∀ pos : Fin u.length, ((u.get pos) idx).val = uL X n d pos idx := by
      intro pos
      have h := List.getElem_of_eq hu (i := pos.1) (by simp)
      simp only [List.getElem_map, List.getElem_range, uW] at h
      simpa using congrFun h idx
    rw [Finset.sum_congr rfl (fun pos _ => by rw [hg pos])]
    rw [Fin.sum_univ_eq_sum_range (fun i => uL X n d i idx * qq X ^ i) u.length, hlen]
    rw [Finset.sum_congr rfl (fun i hi => by
      rw [show uL X n d i idx = (xa X n (aOf X n d) idx).val / qq X ^ i % qq X by
        unfold uL; rw [Nat.mod_eq_of_lt (Finset.mem_range.1 hi)]])]
    rw [sum_digits_mul_pow_eq_mod_pow, Nat.mod_eq_of_lt]
    exact lt_of_lt_of_le (ZMod.val_lt _) (Nat.sub_le _ _)
  have hba : ba X n (aOf X n d) =
      algebraMap X.k K (∏ w, X.cw w ^ (aOf X n d w).val) * hx X (xu X u) := by
    rw [hxu]
    unfold ba hx
    rw [map_prod]
    simp only [map_pow]
  obtain ⟨tt, htr, htt⟩ := h3 κ u (by omega) m' hm' hst
  refine ⟨tt, htr, ?_⟩
  rw [hlen] at htt
  have hγ0 : ∏ w, X.cw w ^ (aOf X n d w).val ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ => pow_ne_zero _ (hX.2.2.2.2.2.2.2.2.2.1 w)
  rw [hba, sm_algebraMap_mul_eq_teichmuller_pow_mul om X.S n m' hn hm' (le_of_lt hq2) _ hγ0]
  set y := algebraMap X.k (AlgebraicClosure X.k) (∏ w, X.cw w ^ (aOf X n d w).val) with hy
  have hy0 : y ≠ 0 := (map_ne_zero _).mpr hγ0
  have hca : ‖om.om y‖ = 1 := by
    obtain ⟨e, he, hr⟩ := om.root y hy0
    have hN' : p ^ e - 1 ≠ 0 := by
      have h2' : 2 ≤ p ^ e := by
        calc 2 ≤ p := (Fact.out : p.Prime).two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right (Fact.out : p.Prime).pos he
      omega
    have h1' : ‖om.om y‖ ^ (p ^ e - 1) = 1 := by rw [← norm_pow, hr, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN').mp h1'
  have hk : -(om.om y ^ m' * sm (K := K) X.k om X.S (qq X ^ n) m' (hx X (xu X u))) -
      om.om y ^ m' * (tt : PadicAlgCl p) =
      -(om.om y ^ m' * ((tt : PadicAlgCl p) + sm (K := K) X.k om X.S (qq X ^ n) m' (hx X (xu X u)))) := by
    ring
  rw [hk, norm_neg, norm_mul, norm_pow, hca, one_pow, one_mul]
  exact htt

end WordOperatorStatements
end G
end PadicSections
