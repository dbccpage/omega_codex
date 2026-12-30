import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.LPolynomialDegree.PlaceOrbits
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.IterateFixedPlaces

noncomputable section

namespace PadicSections
namespace G

open Polynomial

section
variable {kb F : Type} [Field kb] [IsAlgClosed kb] [Field F] [Algebra kb F]

theorem valuation_pow_sub_self_ne_one_of_push_eq (hF : B.IsFunField kb F) (β : B.ConstantPreservingAut₃ kb F) {N : ℕ} (hN : 1 < N)
    (hc : ∀ c : kb, β.σ (algebraMap kb F c) = algebraMap kb F (c ^ N)) {x : F} (hx : β.σ x = x)
    (V : B.HPlace kb F) (hV : B.HPlace.push β V = V) :
    V.1.valuation (x ^ N - x) ≠ 1 := by
  by_cases hxV : x ∈ V.1
  · obtain ⟨c, hc0⟩ := PadicSections.V.CPDeg1_value hF V hxV
    have hs : β.σ (x - algebraMap kb F c) = x - algebraMap kb F (c ^ N) := by
      rw [map_sub, hx, hc]
    have h1 := B.HPlace.push_lt_iff β V (x - algebraMap kb F (c ^ N)) 1
    have e0 : β.σ.symm (x - algebraMap kb F (c ^ N)) = x - algebraMap kb F c := by
      rw [← hs, RingEquiv.symm_apply_apply]
    rw [hV, e0] at h1
    simp only [map_one] at h1
    have h2 : V.1.valuation (x - algebraMap kb F (c ^ N)) < 1 := h1.2 hc0
    have h3 : V.1.valuation (algebraMap kb F (c ^ N - c)) < 1 := by
      have e : algebraMap kb F (c ^ N - c) =
          (x - algebraMap kb F c) - (x - algebraMap kb F (c ^ N)) := by
        rw [map_sub]; ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hc0 h2)
    have h4 : c ^ N = c := by
      by_contra hne
      have e := PadicSections.V.CPDeg1_vconst V (sub_ne_zero.2 hne)
      rw [e] at h3; exact lt_irrefl _ h3
    have h5 : x ^ N - x = (x ^ N - algebraMap kb F c ^ N) - (x - algebraMap kb F c) := by
      rw [← map_pow, h4]; ring
    have h6 : V.1.valuation (x ^ N - algebraMap kb F c ^ N) < 1 := by
      rw [← geom_sum₂_mul, map_mul]
      have hz : (∑ i ∈ Finset.range N, x ^ i * algebraMap kb F c ^ (N - 1 - i)) ∈ V.1 :=
        sum_mem fun i _ => mul_mem (pow_mem hxV _) (pow_mem (V.2.1 c) _)
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 hz)) hc0
    rw [h5]
    exact ne_of_lt (lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h6 hc0))
  · have h1 : 1 < V.1.valuation x := by
      rw [← not_le, V.1.valuation_le_one_iff]; exact hxV
    have h2 : V.1.valuation x < V.1.valuation (x ^ N) := by
      rw [map_pow]; exact lt_self_pow₀ h1 hN
    rw [Valuation.map_sub_eq_of_lt_left _ h2, map_pow]
    exact ne_of_gt (one_lt_pow₀ h1 (by omega))

theorem finite_fixed_places_of_fixes_nonconstant (hF : B.IsFunField kb F) (β : B.ConstantPreservingAut₃ kb F) {N : ℕ} (hN : 1 < N)
    (hc : ∀ c : kb, β.σ (algebraMap kb F c) = algebraMap kb F (c ^ N)) {x : F} (hx : β.σ x = x)
    (hxk : x ∉ Set.range (algebraMap kb F)) :
    {V : B.HPlace kb F | B.HPlace.push β V = V}.Finite := by
  have hy : x ^ N - x ≠ 0 := by
    intro h
    apply hxk
    apply hF.2.2
    refine ⟨X ^ N - X, FiniteField.X_pow_card_sub_X_ne_zero kb hN, ?_⟩
    rw [map_sub, map_pow, aeval_X, h]
  obtain ⟨-, hU, hD, -⟩ := PadicSections.V.CBaseT_base kb F hF
  obtain ⟨D, hDy⟩ := hD _ hy
  refine D.support.finite_toSet.subset fun V hV => ?_
  obtain ⟨t, ht⟩ := hU V
  have h1 := hDy V t ht
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  intro h0
  rw [h0, zpow_zero] at h1
  exact valuation_pow_sub_self_ne_one_of_push_eq hF β hN hc hx V hV h1

end

end G
end PadicSections

namespace PadicSections
namespace G

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {F : Type} [Field F]
  [Algebra (AlgebraicClosure k) F]

theorem aut_pow_algebraMap_eq_pow_pow {Q : ℕ} (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F)
    (hs : ∀ a : AlgebraicClosure k, s.σ (algebraMap _ F a) = algebraMap _ F a ^ Q) (j : ℕ)
    (a : AlgebraicClosure k) :
    (PadicSections.O.ConstantPreservingAutPowers.pow s j).σ (algebraMap _ F a) = algebraMap _ F (a ^ (Q ^ j)) := by
  induction j with
  | zero => simp [PadicSections.O.ConstantPreservingAutPowers.pow_zero_apply]
  | succ j ih => rw [PadicSections.O.ConstantPreservingAutPowers.pow_succ_apply, ih, hs, ← map_pow, ← pow_mul, ← pow_succ]

theorem exists_notMem_range_algebraMap_of_adjoin_eq_top (ι : K →+* F) (hF : B.IsFunField (AlgebraicClosure k) F)
    (hadj : Algebra.adjoin (AlgebraicClosure k) (Set.range ι) = ⊤) :
    ∃ t : K, ι t ∉ Set.range (algebraMap (AlgebraicClosure k) F) := by
  by_contra h
  push Not at h
  have h1 : Algebra.adjoin (AlgebraicClosure k) (Set.range ι) ≤ ⊥ := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨t, rfl⟩
    exact Algebra.mem_bot.2 (h t)
  obtain ⟨-, ⟨x, hx, -⟩, -⟩ := hF
  have h2 : x ∈ (⊥ : Subalgebra (AlgebraicClosure k) F) := h1 (by rw [hadj]; trivial)
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 h2
  exact hx (isAlgebraic_algebraMap c)

theorem finite_places_fixed_by_push_iterate {Q : ℕ} (hQ : 2 ≤ Q) (ι : K →+* F) (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F)
    (hD : ConstantBaseChange.IsConstantBaseChange k K Q F ι s) (hF : B.IsFunField (AlgebraicClosure k) F) (j : ℕ)
    (hj : 1 ≤ j) :
    {V : B.HPlace (AlgebraicClosure k) F | (B.HPlace.push s)^[j] V = V}.Finite := by
  obtain ⟨-, hadj, hfix, hs⟩ := hD
  obtain ⟨t, ht⟩ := exists_notMem_range_algebraMap_of_adjoin_eq_top ι hF hadj
  have hN : 1 < Q ^ j := Nat.one_lt_pow (by omega) (by omega)
  have h := finite_fixed_places_of_fixes_nonconstant hF (PadicSections.O.ConstantPreservingAutPowers.pow s j) hN (aut_pow_algebraMap_eq_pow_pow s hs j)
    (PadicSections.O.ConstantPreservingAutPowers.pow_fix s _ (hfix t) j) ht
  simpa only [PadicSections.O.place_push_pow_eq_iterate₄] using h

end

end G
end PadicSections

namespace PadicSections
namespace G

section
variable {kb F : Type} [Field kb] [Field F] [Algebra kb F]

theorem resV_eq_of_valuation_sub_lt_one (V : B.HPlace kb F) {f : F} {a : kb}
    (h : V.1.valuation (f - algebraMap kb F a) < 1) : ConstantBaseChange.residueValue V f = a := by
  have he : ∃ a : kb, V.1.valuation (f - algebraMap kb F a) < 1 := ⟨a, h⟩
  unfold ConstantBaseChange.residueValue
  rw [dif_pos he]
  have h2 := Classical.choose_spec he
  by_contra hne
  have h3 : V.1.valuation (algebraMap kb F (a - Classical.choose he)) < 1 := by
    have e : algebraMap kb F (a - Classical.choose he) =
        (f - algebraMap kb F (Classical.choose he)) - (f - algebraMap kb F a) := by
      rw [map_sub]; ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h2 h)
  rw [PadicSections.V.CPDeg1_vconst V (sub_ne_zero.2 (Ne.symm hne))] at h3
  exact lt_irrefl _ h3

theorem resV_eq_zero_of_notMem (V : B.HPlace kb F) {f : F} (hf : f ∉ V.1) : ConstantBaseChange.residueValue V f = 0 := by
  have he : ¬ ∃ a : kb, V.1.valuation (f - algebraMap kb F a) < 1 := by
    rintro ⟨a, ha⟩
    apply hf
    have e : f = (f - algebraMap kb F a) + algebraMap kb F a := by ring
    rw [e]
    exact V.1.add_mem _ _ ((V.1.valuation_le_one_iff _).1 ha.le) (V.2.1 a)
  unfold ConstantBaseChange.residueValue
  rw [dif_neg he]

theorem resV_push [IsAlgClosed kb] (hF : B.IsFunField kb F) (s : B.ConstantPreservingAut₃ kb F) {Q : ℕ}
    (hs : ∀ a : kb, s.σ (algebraMap kb F a) = algebraMap kb F a ^ Q) (hQ : 1 ≤ Q) {f : F}
    (hf : s.σ f = f) (V : B.HPlace kb F) :
    ConstantBaseChange.residueValue (B.HPlace.push s V) f = ConstantBaseChange.residueValue V f ^ Q := by
  have hf' : s.σ.symm f = f := by
    conv_lhs => rw [← hf]
    exact RingEquiv.symm_apply_apply _ _
  by_cases hfV : f ∈ V.1
  · obtain ⟨a, ha⟩ := PadicSections.V.CPDeg1_value hF V hfV
    rw [resV_eq_of_valuation_sub_lt_one V ha]
    apply resV_eq_of_valuation_sub_lt_one
    have h1 := B.HPlace.push_lt_iff s V (f - algebraMap kb F (a ^ Q)) 1
    have e0 : s.σ.symm (f - algebraMap kb F (a ^ Q)) = f - algebraMap kb F a := by
      rw [RingEquiv.symm_apply_eq, map_sub, hf, hs, map_pow]
    rw [e0] at h1
    simp only [map_one] at h1
    exact h1.2 ha
  · rw [resV_eq_zero_of_notMem V hfV, zero_pow (by omega)]
    apply resV_eq_zero_of_notMem
    intro h
    apply hfV
    have h2 : s.σ.symm.toRingHom f ∈ V.1 := (ValuationSubring.mem_comap).1 h
    simpa [hf'] using h2

theorem resV_iter [IsAlgClosed kb] (hF : B.IsFunField kb F) (s : B.ConstantPreservingAut₃ kb F) {Q : ℕ}
    (hs : ∀ a : kb, s.σ (algebraMap kb F a) = algebraMap kb F a ^ Q) (hQ : 1 ≤ Q) {f : F}
    (hf : s.σ f = f) (V : B.HPlace kb F) (i : ℕ) :
    ConstantBaseChange.residueValue ((B.HPlace.push s)^[i] V) f = ConstantBaseChange.residueValue V f ^ (Q ^ i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', resV_push hF s hs hQ hf, ih, ← pow_mul, ← pow_succ]

end

end G
end PadicSections

namespace PadicSections
namespace G

theorem pow_pow_eq_self_of_pow_eq_self {L : Type} [Monoid L] {x : L} {Q : ℕ} (h : x ^ Q = x) (i : ℕ) :
    x ^ (Q ^ i) = x := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, pow_mul, ih, h]

theorem pow_pow_geom_sum_mul_eq_pow {L : Type} [Field L] (c : L) {Q d : ℕ} (hd : 1 ≤ d) (hQ : 1 ≤ Q)
    (hc : c ^ (Q ^ d) = c) (t i : ℕ) :
    (c ^ (Q ^ i)) ^ (∑ j ∈ Finset.range (d * t), Q ^ j) =
      (c ^ (∑ j ∈ Finset.range d, Q ^ j)) ^ t := by
  have hP : ∀ r, c ^ (∑ j ∈ Finset.range r, Q ^ j) = ∏ j ∈ Finset.range r, c ^ (Q ^ j) :=
    fun r => (Finset.prod_pow_eq_pow_sum _ _ _).symm
  have hct : ∀ t, c ^ (Q ^ (d * t)) = c := by
    intro t; rw [pow_mul]; exact pow_pow_eq_self_of_pow_eq_self hc t
  have h1 : ∀ t, ∏ j ∈ Finset.range (d * t), c ^ (Q ^ j) = (∏ j ∈ Finset.range d, c ^ (Q ^ j)) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ, Finset.prod_range_add, ih, pow_succ]
      congr 1
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [pow_add, pow_mul, hct]
  set P := ∏ j ∈ Finset.range d, c ^ (Q ^ j) with hPdef
  have h2 : P ^ Q = P := by
    by_cases hc0 : c = 0
    · have : P = 0 := by
        rw [hPdef]
        apply Finset.prod_eq_zero (i := 0) (Finset.mem_range.2 (by omega))
        simp [hc0]
      rw [this, zero_pow (by omega)]
    · have e1 : ∏ j ∈ Finset.range (d + 1), c ^ (Q ^ j) = P * c := by
        rw [Finset.prod_range_succ, hc]
      have e2 : ∏ j ∈ Finset.range (d + 1), c ^ (Q ^ j) = P ^ Q * c := by
        rw [Finset.prod_range_succ', hPdef, ← Finset.prod_pow]
        congr 1
        · refine Finset.prod_congr rfl fun x _ => ?_
          rw [pow_succ, pow_mul]
        · simp
      exact mul_right_cancel₀ hc0 (e2.symm.trans e1)
  rw [hP d, ← hPdef, ← pow_mul, mul_comm, pow_mul, hP, h1, ← pow_mul, mul_comm, pow_mul,
    pow_pow_eq_self_of_pow_eq_self h2]

theorem teichmullerMap_one {k : Type} [Field k] {p : ℕ} [Fact p.Prime] (om : KummerReductionSourceData.TeichmullerMapData k p) :
    om.om 1 = 1 := by
  have h1 : om.om 1 = om.om 1 * om.om 1 := by rw [← om.mul, one_mul]
  have h0 : om.om 1 ≠ 0 := by
    intro h
    obtain ⟨n, hn, hr⟩ := om.root 1 one_ne_zero
    have hp : 2 ≤ p ^ n := by
      have := (Fact.out : p.Prime).two_le
      calc 2 ≤ p := this
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn
    rw [h, zero_pow (by omega)] at hr
    exact zero_ne_one hr
  exact mul_left_cancel₀ h0 (h1.symm.trans (mul_one _).symm)

theorem teichmullerMap_pow {k : Type} [Field k] {p : ℕ} [Fact p.Prime] (om : KummerReductionSourceData.TeichmullerMapData k p)
    (x : AlgebraicClosure k) (t : ℕ) : om.om (x ^ t) = om.om x ^ t := by
  induction t with
  | zero => simp [teichmullerMap_one]
  | succ t ih => rw [pow_succ, om.mul, ih, pow_succ]

end G
end PadicSections

namespace PadicSections
namespace G

theorem mem_periodicPts_of_finite_of_mapsTo {X : Type} {f : X → X} (hf : Function.Injective f) {T : Set X}
    (hT : T.Finite) (hmap : ∀ x ∈ T, f x ∈ T) {x : X} (hx : x ∈ T) :
    x ∈ Function.periodicPts f := by
  have hin : ∀ n, f^[n] x ∈ T := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact hmap _ ih
  obtain ⟨a, b, hab, he⟩ := hT.exists_lt_map_eq_of_forall_mem hin
  refine ⟨b - a, by omega, ?_⟩
  have e : f^[a] (f^[b - a] x) = f^[a] x := by
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hab.le]; exact he.symm
  exact (hf.iterate a) e

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {F : Type} [Field F]
  [Algebra (AlgebraicClosure k) F]

theorem comap_push_eq_of_fixes (ι : K →+* F) (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F)
    (hfix : ∀ x : K, s.σ (ι x) = ι x) (W : B.HPlace (AlgebraicClosure k) F) :
    (B.HPlace.push s W).1.comap ι = W.1.comap ι := by
  ext x
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap]
  change s.σ.symm (ι x) ∈ W.1 ↔ ι x ∈ W.1
  have : s.σ.symm (ι x) = ι x := by
    rw [RingEquiv.symm_apply_eq, hfix]
  rw [this]

theorem comap_push_iterate_eq_of_fixes (ι : K →+* F) (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F)
    (hfix : ∀ x : K, s.σ (ι x) = ι x) (W : B.HPlace (AlgebraicClosure k) F) (i : ℕ) :
    ((B.HPlace.push s)^[i] W).1.comap ι = W.1.comap ι := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', comap_push_eq_of_fixes ι s hfix, ih]

end

end G
end PadicSections
