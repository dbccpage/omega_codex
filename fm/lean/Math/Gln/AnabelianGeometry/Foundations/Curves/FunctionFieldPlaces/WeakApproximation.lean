import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.IdeleDivisor
import Gln.AnabelianGeometry.Foundations.FunctionFields.ZeroBound.Approximation
import Gln.AnabelianGeometry.Foundations.FunctionFields.ZeroBound.Separation

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace WeakApproximationPlaces

open B PrincipalDivisorDegreeZero₃ IdeleDivisorExistence

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem loc (hF : IsFunField ka K) (V : HPlace ka K) {h t : K} (hh : V.1.valuation (h - 1) < 1)
    (ht : IsUnif V t) (a : K) (n : ℤ) :
    ∃ M : ℕ, V.1.valuation ((1 - h) ^ M * a) ≤ V.1.valuation t ^ n := by
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  obtain ⟨k, hk⟩ := ord_ex hF V a ha
  have h1 : V.1.valuation (1 - h) ≤ V.1.valuation t := by
    apply ht.2
    rw [Valuation.map_sub_swap]; exact hh
  refine ⟨(n - k).toNat, ?_⟩
  rw [map_mul, map_pow, hk t ht]
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero V ht)
  calc V.1.valuation (1 - h) ^ (n - k).toNat * V.1.valuation t ^ k
      ≤ V.1.valuation t ^ (n - k).toNat * V.1.valuation t ^ k := by gcongr
    _ = V.1.valuation t ^ (((n - k).toNat : ℤ) + k) := by
        rw [zpow_add₀ h0.ne', zpow_natCast]
    _ ≤ V.1.valuation t ^ n := by
        rw [valuation_unif_zpow_le_zpow_iff ht]; omega

theorem geo (h a : K) (M : ℕ) :
    h * (∑ j ∈ Finset.range M, (1 - h) ^ j) * a - a = -((1 - h) ^ M * a) := by
  have := geom_sum_mul (1 - h) M
  linear_combination (-a) * this

theorem small (W : HPlace ka K) {h : K} (hW : W.1.valuation h ≤ 1) (a : K) (M : ℕ) :
    W.1.valuation (h * (∑ j ∈ Finset.range M, (1 - h) ^ j) * a) ≤ W.1.valuation (h * a) := by
  have hm : h ∈ W.1 := (W.1.valuation_le_one_iff h).1 hW
  have hP : (∑ j ∈ Finset.range M, (1 - h) ^ j) ∈ W.1 :=
    W.1.sum_mem fun j _ => W.1.pow_mem (W.1.sub_mem W.1.one_mem hm) j
  have hP1 := (W.1.valuation_le_one_iff _).2 hP
  rw [mul_right_comm, map_mul (W.1.valuation) (h * a)]
  exact mul_le_of_le_one_right' hP1

theorem piece (hF : IsFunField ka K) (S : Finset (HPlace ka K)) (a t : HPlace ka K → K) (n : ℤ)
    (ht : ∀ V ∈ S, IsUnif V (t V)) (V : HPlace ka K) :
    ∃ e : K, (V ∈ S → V.1.valuation (e * a V - a V) ≤ V.1.valuation (t V) ^ n) ∧
      ∀ W ∈ S, W ≠ V → W.1.valuation (e * a V) ≤ W.1.valuation (t W) ^ n := by
  by_cases hV : V ∈ S
  swap
  · exact ⟨0, fun h => absurd h hV, fun W _ _ => by simp⟩
  have hD : PadicSections.H.AllPlacesDiscrete ka K := fun W => (PadicSections.H.placesDiscreteFiniteDegree_holds ka K hF W).1
  obtain ⟨h, hh1, hh2⟩ := PadicSections.H.placeWeakApproximation_of_placeSeparation PadicSections.H.placeSeparation_holds ka K hD S V (Fin 2)
    (fun i => if i = 0 then 1 else a V) n.toNat
  obtain ⟨M, hM⟩ := loc hF V hh1 (ht V hV) (a V) n
  refine ⟨h * (∑ j ∈ Finset.range M, (1 - h) ^ j), fun _ => ?_, fun W hW hWV => ?_⟩
  · rw [geo, Valuation.map_neg]; exact hM
  · have hu := ht W hW
    have hN : W.1.valuation (t W) ^ n.toNat ≤ W.1.valuation (t W) ^ n := by
      rw [← zpow_natCast, valuation_unif_zpow_le_zpow_iff hu]; omega
    have e0 := hh2 W hW hWV 0 (t W) hu
    have e1 := hh2 W hW hWV 1 (t W) hu
    simp only [if_true, mul_one] at e0
    simp only [show (1 : Fin 2) ≠ 0 from by decide, if_false] at e1
    have hW1 : W.1.valuation h ≤ 1 := e0.trans (pow_le_one₀ zero_le hu.1.le)
    exact (small W hW1 (a V) M).trans (e1.trans hN)

theorem approx (hF : IsFunField ka K) (S : Finset (HPlace ka K)) (a t : HPlace ka K → K) (n : ℤ)
    (ht : ∀ V ∈ S, IsUnif V (t V)) :
    ∃ x : K, ∀ V ∈ S, V.1.valuation (x - a V) ≤ V.1.valuation (t V) ^ n := by
  choose e he1 he2 using piece hF S a t n ht
  refine ⟨∑ V ∈ S, e V * a V, fun W hW => ?_⟩
  have hx : (∑ V ∈ S, e V * a V) - a W = ∑ V ∈ S, (e V * a V - if V = W then a V else 0) := by
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' S W, if_pos hW]
  rw [hx]
  apply Valuation.map_sum_le
  intro V hV
  by_cases hVW : V = W
  · subst hVW; rw [if_pos rfl]; exact he1 V hV
  · rw [if_neg hVW, sub_zero]; exact he2 V W hW (Ne.symm hVW)

end WeakApproximationPlaces
end G
end PadicSections
