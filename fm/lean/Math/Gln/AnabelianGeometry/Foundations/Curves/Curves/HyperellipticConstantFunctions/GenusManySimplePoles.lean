import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticConstantFunctions.OneSimplePole

noncomputable section

open Polynomial Classical

namespace PadicSections
namespace K

universe u

theorem exists_eq_of_sum_single_apply_ne_zero {K F : Type u} [Field K] [Field F] [Algebra K F] {n : ℕ}
    (R : Fin n → B.HPlace K F) (V : B.HPlace K F)
    (hV : (∑ i, Finsupp.single (R i) (1 : ℤ)) V ≠ 0) : ∃ i, R i = V := by
  by_contra hne
  push Not at hne
  apply hV
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [Finsupp.single_apply, if_neg (hne i)]

theorem sum_single_one_apply_nonneg₃ {K F : Type u} [Field K] [Field F] [Algebra K F] {n : ℕ}
    (R : Fin n → B.HPlace K F) (V : B.HPlace K F) :
    0 ≤ (∑ i, Finsupp.single (R i) (1 : ℤ)) V := by
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_nonneg fun i _ => by rw [Finsupp.single_apply]; split_ifs <;> norm_num

theorem divisor_push_sum_single {K F : Type u} [Field K] [Field F] [Algebra K F] (s : B.ConstantPreservingAut₃ K F) {n : ℕ}
    (R : Fin n → B.HPlace K F) :
    B.HDiv.push s (∑ i, Finsupp.single (R i) (1 : ℤ)) =
      ∑ i, Finsupp.single (B.HPlace.push s (R i)) (1 : ℤ) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => divisor_push_single₃ s (R i)

theorem constantOfGenericSimplePoles_of (hPt : PlaceAtSomeChartPoint.{u}) (hUnif : HyperellipticUniformizers.{u}) (hEx : CurvePointHasPlace.{u})
    (hUniq : CurvePointPlaceUnique.{u}) (hDeg1 : HyperellipticPlaceDegreeOne.{u}) (hDiv : HyperellipticDivisorExistsUnique.{u}) (hDeg0 : HyperellipticPrincipalDegreeZero.{u}) :
    ConstantOfGenericSimplePoles.{u} := by
  intro K F _ _ _ _ f g C hs a b R hR hb ha h hh
  have hdeg : 0 < f.natDegree := by rcases hs.2.2.2 with e | e <;> omega
  obtain ⟨s, hc, hx, hy, hs2⟩ := exists_hyperellipticInvolution C hs.2.2.1 hdeg
  have hd1 := hDeg1 K F f g C hs
  have hR' : ∀ i, C.IsFirstChartPoint (B.HPlace.push s (R i)) (a i) (-(b i)) := fun i =>
    at_push_neg_of_involution C s hs2 hc hx hy (hR i)
  have hdisj : ∀ i j, R i ≠ B.HPlace.push s (R j) := fun i j e => by
    have h1 := hR i
    rw [e] at h1
    have ha' : a i = a j := const_unique_of_valuation_sub_lt_one₃ _ h1.1 (hR' j).1
    have hij := ha ha'
    subst hij
    have hb' : b i = -(b i) := const_unique_of_valuation_sub_lt_one₃ _ h1.2 (hR' i).2
    have h2 : (2 : K) * b i = 0 := by linear_combination hb'
    exact hb i ((mul_eq_zero.1 h2).resolve_left hs.2.1)
  have hbr : ∀ W r, C.IsFirstChartPoint W r 0 → (∑ i, Finsupp.single (R i) (1 : ℤ)) W = 0 ∧
      (∑ i, Finsupp.single (B.HPlace.push s (R i)) (1 : ℤ)) W = 0 := fun W r hW => by
    constructor
    · by_contra hne
      obtain ⟨i, hi⟩ := exists_eq_of_sum_single_apply_ne_zero R W hne
      subst hi
      exact hb i (const_unique_of_valuation_sub_lt_one₃ _ (hR i).2 hW.2)
    · by_contra hne
      obtain ⟨i, hi⟩ := exists_eq_of_sum_single_apply_ne_zero (fun i => B.HPlace.push s (R i)) W hne
      rw [← hi] at hW
      exact hb i (neg_eq_zero.1 (const_unique_of_valuation_sub_lt_one₃ _ (hR' i).2 hW.2))
  have hsym := involution_fixes_of_inL hPt hUnif hEx hUniq hDeg1 hDiv hDeg0 C hs s hs2 hc hx hy
    (D := ∑ i, Finsupp.single (R i) (1 : ℤ))
    (E := ∑ i, Finsupp.single (R i) (1 : ℤ) + ∑ i, Finsupp.single (B.HPlace.push s (R i)) (1 : ℤ))
    (fun V => by rw [Finsupp.add_apply]; linarith [sum_single_one_apply_nonneg₃ (fun i => B.HPlace.push s (R i)) V])
    (fun V => by rw [divisor_push_sum_single, Finsupp.add_apply]; linarith [sum_single_one_apply_nonneg₃ R V])
    (fun Bs hBr hBc => by
      rw [divisor_deg_add₁₆, divisor_deg_sum_single hd1, divisor_deg_sum_single hd1, Finset.filter_true_of_mem]
      · omega
      · intro W hW
        obtain ⟨r, hr⟩ := hBr W hW
        rw [Finsupp.add_apply, (hbr W r hr).1, (hbr W r hr).2, add_zero]) hh
  have hh' : B.InL (∑ i, Finsupp.single (B.HPlace.push s (R i)) (1 : ℤ)) h := by
    have := inL_push_apply s hh
    rwa [divisor_push_sum_single, hsym] at this
  apply hyperellipticPolelessConstant_of hPt hUnif K F f g C hs h
  refine inL_zero_of_disjoint_support (fun V => ?_) hh hh'
  by_contra hne
  push Not at hne
  obtain ⟨i, hi⟩ := exists_eq_of_sum_single_apply_ne_zero R V hne.1
  obtain ⟨j, hj⟩ := exists_eq_of_sum_single_apply_ne_zero (fun i => B.HPlace.push s (R i)) V hne.2
  exact hdisj i j (hi.trans hj.symm)

end K
end PadicSections

end
