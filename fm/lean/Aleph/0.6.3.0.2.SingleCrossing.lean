import Aleph.«0.6.3.0.1.ActivationScore»

/-!
# Aleph.«0.6.3.0.2.SingleCrossing»

AuthorityEffect: None.

Absorbed from `fm/lean/Math/WitnessedDifference/SingleCrossing.lean`
(blob `101a2e6724ad1c194abd6c0d49bd492a976a7bd4`).
Declarations keep their statements and the namespace `WitnessedDifference.SingleCrossing`.
Terms: `MeanValueOn` is a supplied witness property. The rational quadratic constructs its witnesses.
This module does not infer a sign pattern from primitive capability or defect assumptions, and it does not construct a real mean-value theorem.
Init only.
-/

/-! F3: strict reversal from an explicit mean-value witness property.
The interval and ordered field are supplied. MeanValueOn is a hypothesis, not
a real-analysis construction or a consequence of differentiability over an
arbitrary ordered field. The rational quadratic example constructs its witnesses.
No sign pattern is inferred from primitive capability/defect assumptions. -/
namespace WitnessedDifference.SingleCrossing
open Lean.Grind Std LocalCalculus ConstructiveOrderedField
open Preorder OrderedAdd
universe u
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R]
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

/-- Every nondegenerate closed subinterval has an interior derivative witness
whose slope realizes its secant. This includes endpoint compatibility. -/
def MeanValueOn (f : R → R) (lo hi : R) : Prop :=
  ∀ x y, lo ≤ x → x < y → y ≤ hi →
    ∃ c v, x < c ∧ c < y ∧ HasDerivAt f c v ∧ f y-f x = v*(y-x)

def DerivativeOn (f d : R → R) (lo hi : R) : Prop :=
  ∀ x, lo < x → x < hi → HasDerivAt f x (d x)

/-- Strict signs on both open sides; no sign is required at the crossing. -/
def CrossesOn (d : R → R) (lo star hi : R) : Prop :=
  (∀ x, lo < x → x < star → 0 < d x) ∧
  (∀ x, star < x → x < hi → d x < 0)

theorem secant_from_derivative {f d : R → R} {lo hi x y : R}
    (hm : MeanValueOn f lo hi) (hd : DerivativeOn f d lo hi)
    (hx : lo ≤ x) (hxy : x < y) (hy : y ≤ hi) :
    ∃ c, x < c ∧ c < y ∧ f y-f x = d c*(y-x) := by
  obtain ⟨c,v,hxc,hcy,hv,he⟩ := hm x y hx hxy hy
  have hvd := deriv_unique hv (hd c (Preorder.lt_of_le_of_lt hx hxc) (Preorder.lt_of_lt_of_le hcy hy))
  exact ⟨c,hxc,hcy,by simpa only [hvd] using he⟩

theorem increasing_before {f d : R → R} {lo star hi x y : R}
    (hm : MeanValueOn f lo hi) (hd : DerivativeOn f d lo hi)
    (hs : CrossesOn d lo star hi) (hstar : star ≤ hi)
    (hx : lo ≤ x) (hxy : x < y) (hy : y ≤ star) : f x < f y := by
  obtain ⟨c,hxc,hcy,he⟩ := secant_from_derivative hm hd hx hxy (Std.le_trans hy hstar)
  have hp := hs.1 c (Preorder.lt_of_le_of_lt hx hxc) (Preorder.lt_of_lt_of_le hcy hy)
  apply sub_pos_iff.mp
  rw [he]
  exact OrderedRing.mul_pos hp (sub_pos_iff.mpr hxy)

theorem decreasing_after {f d : R → R} {lo star hi x y : R}
    (hm : MeanValueOn f lo hi) (hd : DerivativeOn f d lo hi)
    (hs : CrossesOn d lo star hi) (hstar : lo ≤ star)
    (hx : star ≤ x) (hxy : x < y) (hy : y ≤ hi) : f y < f x := by
  obtain ⟨c,hxc,hcy,he⟩ := secant_from_derivative hm hd (Std.le_trans hstar hx) hxy hy
  have hn := hs.2 c (Preorder.lt_of_le_of_lt hx hxc) (Preorder.lt_of_lt_of_le hcy hy)
  have hp : f y-f x < 0 := by
    rw [he]
    simpa only [Semiring.zero_mul] using
      OrderedRing.mul_lt_mul_of_pos_right hn (sub_pos_iff.mpr hxy)
  have hn : 0 < -(f y-f x) := neg_pos_iff.mpr hp
  rw [AddCommGroup.neg_sub] at hn
  exact sub_pos_iff.mp hn

theorem strict_maximum {f d : R → R} {lo star hi x : R}
    (hm : MeanValueOn f lo hi) (hd : DerivativeOn f d lo hi)
    (hs : CrossesOn d lo star hi) (hlo : lo ≤ star) (hhi : star ≤ hi)
    (hx : lo ≤ x) (hy : x ≤ hi) (hne : x ≠ star) : f x < f star := by
  by_cases h : x ≤ star
  · exact increasing_before hm hd hs hhi hx
      (ConstructiveOrderedField.lt_of_le_of_ne h hne) (Std.le_refl star)
  · exact decreasing_after hm hd hs hlo (Std.le_refl star)
      (ConstructiveOrderedField.lt_of_not_le h) hy

theorem maximum_unique {f d : R → R} {lo star hi x : R}
    (hm : MeanValueOn f lo hi) (hd : DerivativeOn f d lo hi)
    (hs : CrossesOn d lo star hi) (hlo : lo ≤ star) (hhi : star ≤ hi)
    (hx : lo ≤ x) (hy : x ≤ hi) (he : f x = f star) : x = star := by
  by_cases h : x = star
  · exact h
  · have hlt := strict_maximum hm hd hs hlo hhi hx hy h
    rw [he] at hlt
    exact False.elim (Preorder.lt_irrefl _ hlt)

theorem unit_maximum {f d : R → R} {star : R}
    (hm : MeanValueOn f 0 1) (hd : DerivativeOn f d 0 1)
    (hs : CrossesOn d 0 star 1) (hlo : 0 ≤ star) (hhi : star ≤ 1) :
    UnitLocalMax f star := by
  refine ⟨1,OrderedRing.zero_lt_one,fun x hx hy _ => ?_⟩
  by_cases he : x = star
  · exact he ▸ Std.le_refl (f star)
  · exact Preorder.le_of_lt (strict_maximum hm hd hs hlo hhi hx hy he)

theorem unit_crossing_stationary {f d : R → R} {star : R}
    (hm : MeanValueOn f 0 1) (hd : DerivativeOn f d 0 1)
    (hs : CrossesOn d 0 star 1) (hlo : 0 < star) (hhi : star < 1) : d star = 0 :=
  interior_max_deriv_zero hlo hhi (hd star hlo hhi)
    (unit_maximum hm hd hs (Preorder.le_of_lt hlo) (Preorder.le_of_lt hhi))

/-- Local agreement is proved with an explicit positive radius. -/
theorem derivative_of_nearby_agreement {f g : R → R} {a v r : R}
    (hf : HasDerivAt f a v) (hr : 0 < r) (ha : g a=f a)
    (hg : ∀ h, mag h < r → g (a+h)=f (a+h)) : HasDerivAt g a v := by
  intro e he
  obtain ⟨d,hd,hh⟩ := hf e he
  refine ⟨meet d r,meet_pos hd hr,fun h hn hb => ?_⟩
  have hbd := Preorder.lt_of_lt_of_le hb (meet_le_left d r)
  have hbr := Preorder.lt_of_lt_of_le hb (meet_le_right d r)
  change mag ((g (a+h)-g a)/h-v) < e
  rw [hg h hbr,ha]
  exact hh h hn hbd

theorem activation_reversal {C D c d : R → R} {lo star hi : R}
    (hC : DerivativeOn C c lo hi) (hD : DerivativeOn D d lo hi)
    (hm : MeanValueOn (ActivationScore.score C D) lo hi)
    (hs : CrossesOn (fun x => ActivationScore.slope C D x (c x) (d x)) lo star hi)
    (hlo : lo ≤ star) (hhi : star ≤ hi) :
    ∀ x, lo ≤ x → x ≤ hi → x ≠ star →
      ActivationScore.score C D x < ActivationScore.score C D star := by
  have hd : DerivativeOn (ActivationScore.score C D)
      (fun x => ActivationScore.slope C D x (c x) (d x)) lo hi :=
    fun x hx hy => ActivationScore.activation_derivative (hC x hx hy) (hD x hx hy)
  exact fun _ hx hy hn => strict_maximum hm hd hs hlo hhi hx hy hn

/- Original integer sign proofs copied verbatim below, within a new namespace.
They are assumption projections, not monotonicity or differentiability proofs. -/
namespace SourceInteger
def SingleCrossing (derivative : Int → Int) (alphaStar : Int) : Prop :=
  (∀ alpha, alpha < alphaStar → 0 < derivative alpha) ∧
  (∀ alpha, alphaStar < alpha → derivative alpha < 0)

theorem sign_positive_before_single_crossing
    (derivative : Int → Int) (alphaStar alpha : Int)
    (h : SingleCrossing derivative alphaStar)
    (hlt : alpha < alphaStar) :
    0 < derivative alpha :=
  h.1 alpha hlt

theorem sign_negative_after_single_crossing
    (derivative : Int → Int) (alphaStar alpha : Int)
    (h : SingleCrossing derivative alphaStar)
    (hgt : alphaStar < alpha) :
    derivative alpha < 0 :=
  h.2 alpha hgt

def alwaysPositiveDerivative (_alpha : Int) : Int := 1

theorem always_positive_derivative_has_no_negative_side :
    ¬ ∃ alpha : Int, alwaysPositiveDerivative alpha < 0 := by
  intro h
  cases h with
  | intro alpha hneg =>
      change (1 : Int) < 0 at hneg
      have hnot : ¬ (1 : Int) < 0 := by
        decide
      exact hnot hneg


end SourceInteger

open FiniteHermitianization ActivationScore

def peakSlope (x : Q) : Q := 1-x-x

theorem peak_derivative_on (lo hi : Q) : DerivativeOn peak peakSlope lo hi :=
  fun x _ _ => peak_derivative x

theorem peak_mean_value (lo hi : Q) : MeanValueOn peak lo hi := by
  intro x y _ hxy _
  let h := half (y-x)
  let c := x+h
  have hp : (0:Q) < h := half_pos (sub_pos_iff.mpr hxy)
  have hc : x < c := by simpa only [c,Q.add_zero] using add_lt_right x hp
  have hb : c < y := by
    have hh := add_lt_right x (half_lt (sub_pos_iff.mpr hxy))
    have he : x+(y-x)=y := by rat_ring
    simpa only [c,h,he] using hh
  have hsum : c+c=x+y := by
    calc
      c+c = x+x+(h+h) := by dsimp [c]; rat_ring
      _ = x+y := by rw [show h+h=y-x from half_add (y-x)]; rat_ring
  refine ⟨c,peakSlope c,hc,hb,peak_derivative c,?_⟩
  calc
    peak y-peak x = (1-(x+y))*(y-x) := by unfold peak score; rat_ring
    _ = (1-(c+c))*(y-x) := by rw [hsum]
    _ = peakSlope c*(y-x) := by unfold peakSlope; rat_ring

theorem peak_strict_crossing : CrossesOn peakSlope (0:Q) mid 1 := by
  have hmid : mid+mid=(1:Q) := by decide
  constructor
  · intro x _ hx
    have hs : x+x < mid+mid :=
      Preorder.lt_trans (add_lt_right x hx) (by simpa only [Q.add_comm] using add_lt_right mid hx)
    rw [hmid] at hs
    have he : peakSlope x=1-(x+x) := by unfold peakSlope; rat_ring
    rw [he]
    exact sub_pos_iff.mpr hs
  · intro x hx _
    have hs : mid+mid < x+x :=
      Preorder.lt_trans (add_lt_right mid hx) (by simpa only [Q.add_comm] using add_lt_right x hx)
    rw [hmid] at hs
    have he : peakSlope x=1-(x+x) := by unfold peakSlope; rat_ring
    rw [he]
    have hp : (0:Q) < x+x-1 := sub_pos_iff.mpr hs
    have hn := ConstructiveOrderedField.neg_lt_neg hp
    simpa only [AddCommGroup.neg_sub,Q.neg_zero] using hn

theorem peak_strict_global_maximum (x : Q) (hx : 0 ≤ x) (hy : x ≤ 1)
    (hne : x ≠ mid) : peak x < peak mid :=
  strict_maximum (peak_mean_value 0 1) (peak_derivative_on 0 1)
    peak_strict_crossing (Preorder.le_of_lt mid_interior.1) (Preorder.le_of_lt mid_interior.2) hx hy hne

theorem peak_unique_maximizer (x : Q) (hx : 0 ≤ x) (hy : x ≤ 1)
    (he : peak x=peak mid) : x=mid :=
  maximum_unique (peak_mean_value 0 1) (peak_derivative_on 0 1)
    peak_strict_crossing (Preorder.le_of_lt mid_interior.1) (Preorder.le_of_lt mid_interior.2) hx hy he

/-- Endpoint continuity is not part of DerivativeOn's open-interval contract. -/
def endpointSpike (x : Q) : Q := if x=1 then 1 else peak x

theorem endpoint_spike_derivative : DerivativeOn endpointSpike peakSlope (0:Q) 1 := by
  intro x _ hx
  have hxne : x ≠ 1 := Preorder.ne_of_lt hx
  apply derivative_of_nearby_agreement (peak_derivative x)
    (sub_pos_iff.mpr hx : (0:Q) < 1-x)
  · simp only [endpointSpike,hxne,if_false]
  · intro h hh
    have hb : h < 1-x := Preorder.lt_of_le_of_lt (le_mag h) hh
    have hsum := add_lt_right x hb
    have he : x+(1-x)=(1:Q) := by rat_ring
    rw [he] at hsum
    simp only [endpointSpike,Preorder.ne_of_lt hsum,if_false]

theorem endpoint_spike_wins : endpointSpike mid < endpointSpike 1 := by decide

theorem endpoint_spike_not_mean_value : ¬ MeanValueOn endpointSpike (0:Q) 1 := by
  intro hm
  have h := strict_maximum hm endpoint_spike_derivative peak_strict_crossing
    (Preorder.le_of_lt mid_interior.1) (Preorder.le_of_lt mid_interior.2)
    (show (0:Q) ≤ 1 by decide) (Std.le_refl 1) (by decide : (1:Q) ≠ mid)
  exact (ConstructiveOrderedField.not_lt_of_le (Preorder.le_of_lt endpoint_spike_wins)) h

#print axioms secant_from_derivative
#print axioms increasing_before
#print axioms decreasing_after
#print axioms strict_maximum
#print axioms maximum_unique
#print axioms unit_maximum
#print axioms unit_crossing_stationary
#print axioms derivative_of_nearby_agreement
#print axioms activation_reversal
#print axioms SourceInteger.sign_positive_before_single_crossing
#print axioms SourceInteger.sign_negative_after_single_crossing
#print axioms SourceInteger.always_positive_derivative_has_no_negative_side
#print axioms peak_derivative_on
#print axioms peak_mean_value
#print axioms peak_strict_crossing
#print axioms peak_strict_global_maximum
#print axioms peak_unique_maximizer
#print axioms endpoint_spike_derivative
#print axioms endpoint_spike_wins
#print axioms endpoint_spike_not_mean_value

end WitnessedDifference.SingleCrossing
