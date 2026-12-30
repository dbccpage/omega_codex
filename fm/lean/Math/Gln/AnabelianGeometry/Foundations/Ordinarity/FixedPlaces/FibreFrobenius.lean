import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.FixedPlaces.DisjointFibres

universe u

namespace PadicSections
namespace O

open PadicSections.B

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

section
variable (hu : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
  (hdiv : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
  {P0 : HPlace k F} {n : ℤ} (hn : 1 ≤ n) {w : F} (hw1 : InL (Finsupp.single P0 n) w)
  (hw0 : ¬ InL (Finsupp.single P0 (n - 1)) w)
include hu hdiv hn hw1 hw0

open Classical in
theorem sum_chosenDivisorOf_sub_const_zeros (hdp : ∀ D ∈ Prin k F, HDiv.deg D = 0) (hdeg1 : ∀ V : HPlace k F, V.deg = 1)
    (y : k) :
    ∑ V ∈ (ChosenDivisorOf (w - algebraMap k F y) : HDiv k F).support.erase P0,
      (ChosenDivisorOf (w - algebraMap k F y) : HDiv k F) V = n := by
  classical
  set D : HDiv k F := ChosenDivisorOf (w - algebraMap k F y) with hDdef
  have hne := singlePole_sub_algebraMap_ne_zero hu hdiv hn hw1 hw0 y
  have h0 := hdp D ⟨_, hne, isDivOf_chosenDivisorOf hdiv hne⟩
  have hP := (chosenDivisorOf_sub_const_pole_and_nonneg hu hdiv hn hw1 hw0 y).1
  rw [← hDdef] at hP
  have hmem : P0 ∈ D.support := by rw [Finsupp.mem_support_iff, hP]; omega
  have hs : HDiv.deg D = ∑ V ∈ D.support, D V := by
    unfold HDiv.deg Finsupp.sum
    refine Finset.sum_congr rfl fun V _ => ?_
    show D V * (V.deg : ℤ) = D V
    rw [hdeg1]; simp
  rw [hs, ← Finset.add_sum_erase _ _ hmem, hP] at h0
  omega

open Classical in
theorem valuation_sub_const_lt_one_of_mem_support_erase (y : k) (V : HPlace k F)
    (hV : V ∈ (ChosenDivisorOf (w - algebraMap k F y) : HDiv k F).support.erase P0) :
    V.1.valuation (w - algebraMap k F y) < 1 := by
  rw [Finset.mem_erase, Finsupp.mem_support_iff] at hV
  have h0 := (chosenDivisorOf_sub_const_pole_and_nonneg hu hdiv hn hw1 hw0 y).2 V hV.1
  obtain ⟨t, ht⟩ := hu V
  have hD := isDivOf_chosenDivisorOf hdiv (singlePole_sub_algebraMap_ne_zero hu hdiv hn hw1 hw0 y)
  rw [← zpow_zero (V.1.valuation t), valuation_lt_uniformizer_zpow_iff V ht hD]
  omega

theorem chosenDivisorOf_sub_const_pow_push (pi : ConstantPreservingAut₃ k F) (Q : ℕ)
    (hpi : ∀ c : k, pi.σ (algebraMap k F c) = algebraMap k F (c ^ Q)) (hpw : pi.σ w = w)
    (y : k) (V : HPlace k F) :
    (ChosenDivisorOf (w - algebraMap k F (y ^ Q)) : HDiv k F) (HPlace.push pi V) =
      (ChosenDivisorOf (w - algebraMap k F y) : HDiv k F) V := by
  have h1 := isDivOf_map_divisor_push pi (isDivOf_chosenDivisorOf hdiv (singlePole_sub_algebraMap_ne_zero hu hdiv hn hw1 hw0 y))
  rw [map_sub, hpw, hpi] at h1
  have h2 := isDivOf_chosenDivisorOf hdiv (singlePole_sub_algebraMap_ne_zero hu hdiv hn hw1 hw0 (y ^ Q))
  rw [isDivOf_eq_of_exists_uniformizer hu h2 h1, HDiv.push_apply]

theorem chosenDivisorOf_sub_const_pow_iterate_push (pi : ConstantPreservingAut₃ k F) (Q : ℕ)
    (hpi : ∀ c : k, pi.σ (algebraMap k F c) = algebraMap k F (c ^ Q)) (hpw : pi.σ w = w)
    (y : k) (V : HPlace k F) : ∀ m : ℕ,
    (ChosenDivisorOf (w - algebraMap k F (y ^ (Q ^ m))) : HDiv k F) ((HPlace.push pi)^[m] V) =
      (ChosenDivisorOf (w - algebraMap k F y) : HDiv k F) V
  | 0 => by simp
  | m + 1 => by
    rw [Function.iterate_succ_apply', pow_succ, pow_mul,
      chosenDivisorOf_sub_const_pow_push hu hdiv hn hw1 hw0 pi Q hpi hpw]
    exact chosenDivisorOf_sub_const_pow_iterate_push pi Q hpi hpw y V m

end

end O
end PadicSections
