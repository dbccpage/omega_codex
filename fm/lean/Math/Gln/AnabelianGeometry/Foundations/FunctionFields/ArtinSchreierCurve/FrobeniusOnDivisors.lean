import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.ArtinSchreierCurve.FrobeniusHyperellipticModel
import Gln.AnabelianGeometry.Foundations.FunctionFields.ArtinSchreierCurve.FrobeniusOnPlaces

noncomputable section

open Polynomial

namespace PadicSections
namespace H

open PadicSections.K PadicSections.K.RiemannRochSubspace₂ Classical

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem isDivOf_push₂ (s : B.ConstantPreservingAut₃ K F) {f : F} {D : B.HDiv K F} (hD : B.IsDivOf K F f D) :
    B.IsDivOf K F (s.σ f) (B.HDiv.push s D) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, B.HPlace.push s V = W := ⟨_, B.HPlace.push_inv s W⟩
  rw [B.HDiv.push_apply, ← map_zpow₀, B.HPlace.push_eq_iff, map_zpow₀, map_zpow₀,
    RingEquiv.symm_apply_apply]
  exact hD V _ (B.IsUnif.of_push s V ht)

theorem isDivOf_mul_add {f g : F} {D E : B.HDiv K F} (hD : B.IsDivOf K F f D)
    (hE : B.IsDivOf K F g E) : B.IsDivOf K F (f * g) (D + E) := fun V t ht => by
  rw [map_mul, hD V t ht, hE V t ht, Finsupp.add_apply, zpow_add₀ (B.Voc_unif_ne_zero V ht)]

theorem inL_mul_map_of_isDivOf_push_sub (s : B.ConstantPreservingAut₃ K F) {h f : F} {E : B.HDiv K F}
    (hh : B.IsDivOf K F h (B.HDiv.push s E - E)) (hf : B.InL E f) : B.InL E (h * s.σ f) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, B.HPlace.push s V = W := ⟨_, B.HPlace.push_inv s W⟩
  have ht' := B.IsUnif.of_push s V ht
  have h1 := hf V _ ht'
  have h2 : (B.HPlace.push s V).1.valuation (s.σ f) ≤
      (B.HPlace.push s V).1.valuation (t ^ (-(E V))) := by
    rw [B.HPlace.push_le_iff, RingEquiv.symm_apply_apply, map_zpow₀, map_zpow₀]; exact h1
  have h3 := hh (B.HPlace.push s V) t ht
  rw [Finsupp.sub_apply, B.HDiv.push_apply] at h3
  rw [map_mul, h3]
  calc (B.HPlace.push s V).1.valuation t ^ (E V - E (B.HPlace.push s V)) *
        (B.HPlace.push s V).1.valuation (s.σ f)
      ≤ (B.HPlace.push s V).1.valuation t ^ (E V - E (B.HPlace.push s V)) *
        (B.HPlace.push s V).1.valuation t ^ (-(E V)) := by
        rw [map_zpow₀] at h2; exact mul_le_mul' le_rfl h2
    _ = (B.HPlace.push s V).1.valuation t ^ (-(E (B.HPlace.push s V))) := by
        rw [← zpow_add₀ (B.Voc_unif_ne_zero _ ht)]; ring_nf

theorem finite_fixed_effective_divisors (s : B.ConstantPreservingAut₃ K F) (hdeg : ∀ V : B.HPlace K F, V.deg = 1) (n : ℕ)
    (hfix : ∀ j, 1 ≤ j → j ≤ n → {V : B.HPlace K F | (B.HPlace.push s)^[j] V = V}.Finite) :
    {E : B.HDiv K F | (∀ V, 0 ≤ E V) ∧ B.HDiv.deg E = n ∧ B.HDiv.push s E = E}.Finite := by
  set Fx : Set (B.HPlace K F) := ⋃ j ∈ Finset.Icc 1 n, {V | (B.HPlace.push s)^[j] V = V}
  have hFx : Fx.Finite := (Finset.Icc 1 n).finite_toSet.biUnion fun j hj => by
    rw [Finset.mem_coe, Finset.mem_Icc] at hj; exact hfix j hj.1 hj.2
  have hsupp : ∀ E : B.HDiv K F, (∀ V, 0 ≤ E V) → B.HDiv.deg E = n → B.HDiv.push s E = E →
      ∀ V ∈ E.support, V ∈ Fx := by
    intro E hE hdE hpE V hV
    have horb : ∀ i, E ((B.HPlace.push s)^[i] V) = E V := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply', ← ih]
        conv_lhs => rw [← hpE]
        exact B.HDiv.push_apply s E _
    have hcard : E.support.card ≤ n := by
      have hs : B.HDiv.deg E = ∑ W ∈ E.support, E W := by
        unfold B.HDiv.deg Finsupp.sum
        exact Finset.sum_congr rfl fun W _ => by show E W * (W.deg : ℤ) = E W; rw [hdeg W]; simp
      have h1 : E.support.card • (1 : ℤ) ≤ ∑ W ∈ E.support, E W :=
        Finset.card_nsmul_le_sum _ _ _ fun W hW => by
          have := Finsupp.mem_support_iff.1 hW
          have := hE W
          omega
      rw [← hs, hdE, nsmul_eq_mul, mul_one] at h1
      exact_mod_cast h1
    have hmaps : ∀ i ∈ Finset.range (n + 1), (B.HPlace.push s)^[i] V ∈ E.support := by
      intro i _
      rw [Finsupp.mem_support_iff, horb i]
      exact Finsupp.mem_support_iff.1 hV
    obtain ⟨i, hi, i', hi', hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (by rw [Finset.card_range]; omega) hmaps
    have key : ∀ a b, a < b → b ≤ n → (B.HPlace.push s)^[a] V = (B.HPlace.push s)^[b] V →
        V ∈ Fx := by
      intro a b hab hb he
      have he' : (B.HPlace.push s)^[a] ((B.HPlace.push s)^[b - a] V) = (B.HPlace.push s)^[a] V := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hab.le]; exact he.symm
      have := (B.HPlace.push_injective s).iterate a he'
      exact Set.mem_biUnion (x := b - a) (by rw [Finset.mem_coe, Finset.mem_Icc]; omega) this
    rw [Finset.mem_range] at hi hi'
    rcases lt_or_gt_of_ne hne with h | h
    · exact key i i' h (by omega) heq
    · exact key i' i h (by omega) heq.symm
  have : Finite Fx := hFx.to_subtype
  let φ : B.HDiv K F → (Fx → ℤ) := fun E V => E V.1
  refine Set.Finite.of_finite_image ?_ ?_ (f := φ)
  · refine (Set.Finite.pi (t := fun _ : Fx => Set.Icc (0 : ℤ) n) fun _ => Set.finite_Icc _ _).subset ?_
    rintro _ ⟨E, ⟨hE, hdE, hpE⟩, rfl⟩ V _
    refine ⟨hE V, ?_⟩
    by_cases h0 : 0 < E V.1
    · have := PadicSections.K.RiemannRochDimensionChain.deg_pos_of hdeg E hE V.1 h0
      rw [hdE] at this; exact this
    · have := hE V.1
      show E V.1 ≤ n
      omega
  · rintro E ⟨hE, hdE, hpE⟩ E' ⟨hE', hdE', hpE'⟩ hφ
    ext V
    by_cases hV : V ∈ Fx
    · exact congrFun hφ ⟨V, hV⟩
    · have h1 : V ∉ E.support := fun h => hV (hsupp E hE hdE hpE V h)
      have h2 : V ∉ E'.support := fun h => hV (hsupp E' hE' hdE' hpE' V h)
      rw [Finsupp.notMem_support_iff.1 h1, Finsupp.notMem_support_iff.1 h2]

end

theorem artinSchreierHyperelliptic_exists_place_at2_zero (q : ℕ) [hq : Fact q.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k q]
    [IsDomain (ArtinSchreierRing q k)] (h2 : q ≠ 2) :
    ∃ P : B.HPlace k (ArtinSchreierFunctionField q k), (ArtinSchreierHyperellipticCurve q k).IsSecondChartPoint ((q - 1) / 2) P 0 0 ∧
      ∀ V, (∃ a b, (ArtinSchreierHyperellipticCurve q k).IsFirstChartPoint V a b) ∨ V = P := by
  have hs := kSmooth_X_pow_sub_X q k h2
  have hq2 := hq.out.two_le
  have hodd : q % 2 = 1 := Nat.odd_iff.1 (hq.out.odd_of_ne_two h2)
  have hcoef : (X ^ q - X : k[X]).coeff (2 * ((q - 1) / 2) + 2) = 0 := by
    have e : 2 * ((q - 1) / 2) + 2 = q + 1 := by omega
    rw [e, coeff_sub, coeff_X_pow, coeff_X, if_neg (by omega), if_neg (by omega), sub_zero]
  obtain ⟨P, hP⟩ := (curvePointHasPlace_holds.{0} k _ _ _ (ArtinSchreierHyperellipticCurve q k) hs).2 0 (by rw [hcoef]; ring)
  refine ⟨P, hP, fun V => ?_⟩
  rcases placeAtSomeChartPoint_holds.{0} k _ _ _ (ArtinSchreierHyperellipticCurve q k) hs V with h | ⟨w, hw⟩
  · exact Or.inl h
  · have h1 := (placePointOnCurve_holds.{0} k _ _ _ (ArtinSchreierHyperellipticCurve q k) hs V).2 w hw
    rw [hcoef] at h1
    have hw0 : w = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
    rw [hw0] at hw
    exact Or.inr ((curvePointPlaceUnique_holds.{0} k _ _ _ (ArtinSchreierHyperellipticCurve q k) hs V P).2 0 hw hP)

end H
end PadicSections

end
