import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticOctic.ClassMapEquivariance
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticOctic.PlaceValuations
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.Main

noncomputable section

open Polynomial

namespace PadicSections
namespace H

open PadicSections.K Classical

section
variable {Om F : Type} [Field Om] [Field F] [Algebra Om F] {f : Om[X]}

theorem at2_push_of_lifts (C : KCurve Om F f) (g : ℕ) (σ : Om ≃+* Om) (s : B.ConstantPreservingAut₃ Om F)
    (hs : C.Lifts σ s.σ) (V : B.HPlace Om F) (u w : Om) (h : C.IsSecondChartPoint g V u w) :
    C.IsSecondChartPoint g (B.HPlace.push s V) (σ u) (σ w) := by
  have hx : s.σ.symm C.x = C.x := by rw [RingEquiv.symm_apply_eq]; exact hs.2.1.symm
  have hy : s.σ.symm C.y = C.y := by rw [RingEquiv.symm_apply_eq]; exact hs.2.2.symm
  have hc : ∀ c : Om, s.σ.symm (algebraMap Om F (σ c)) = algebraMap Om F c := fun c => by
    rw [RingEquiv.symm_apply_eq]; exact (hs.1 c).symm
  constructor
  · have h1 := (B.HPlace.push_lt_iff s V (C.x⁻¹ - algebraMap Om F (σ u)) 1).2
      (by simp only [map_sub, map_inv₀, hx, hc, map_one]; exact h.1)
    rwa [map_one] at h1
  · have h1 := (B.HPlace.push_lt_iff s V (C.y / C.x ^ (g + 1) - algebraMap Om F (σ w)) 1).2
      (by simp only [map_sub, map_div₀, map_pow, hx, hy, hc, map_one]; exact h.2)
    rwa [map_one] at h1

theorem at_iter (C : KCurve Om F f) (σ : Om ≃+* Om) (s : B.ConstantPreservingAut₃ Om F)
    (hs : C.Lifts σ s.σ) (j : ℕ) (V : B.HPlace Om F) (a b : Om) (h : C.IsFirstChartPoint V a b) :
    C.IsFirstChartPoint ((B.HPlace.push s)^[j] V) (σ^[j] a) (σ^[j] b) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact at_push_of_lifts C σ s hs _ _ _ ih

theorem coord_unique_of_at (C : KCurve Om F f) (V : B.HPlace Om F) {a b a' b' : Om}
    (h : C.IsFirstChartPoint V a b) (h' : C.IsFirstChartPoint V a' b') : a = a' ∧ b = b' := by
  have key : ∀ (z : F) (c c' : Om), V.1.valuation (z - algebraMap Om F c) < 1 →
      V.1.valuation (z - algebraMap Om F c') < 1 → c = c' := by
    intro z c c' h1 h2
    by_contra hne
    have h3 : V.1.valuation (algebraMap Om F (c' - c)) < 1 := by
      have e : algebraMap Om F (c' - c) = (z - algebraMap Om F c) - (z - algebraMap Om F c') := by
        rw [map_sub]; ring
      rw [e]
      exact lt_of_le_of_lt (V.1.valuation.map_sub _ _) (max_lt h1 h2)
    rw [valuation_const_eq_one_of_ne_zero₅ V (sub_ne_zero.2 (Ne.symm hne))] at h3
    exact lt_irrefl _ h3
  exact ⟨key _ _ _ h.1 h'.1, key _ _ _ h.2 h'.2⟩

end

theorem finite_periodic_places_of_semilinear {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {f : K[X]} {g : ℕ} (C : KCurve K F f) (hs : KSmooth f g) (σ : K ≃+* K) (Φ : B.ConstantPreservingAut₃ K F)
    (hL : C.Lifts σ Φ.σ) (j : ℕ) (hfin : {a : K | σ^[j] a = a}.Finite) (P : B.HPlace K F)
    (hP : ∀ V, (∃ a b, C.IsFirstChartPoint V a b) ∨ V = P) :
    {V : B.HPlace K F | (B.HPlace.push Φ)^[j] V = V}.Finite := by
  set Z := {a : K | σ^[j] a = a}
  have hsub : {V : B.HPlace K F | (B.HPlace.push Φ)^[j] V = V} ⊆
      {P} ∪ ⋃ a ∈ Z, ⋃ b ∈ Z, {V | C.IsFirstChartPoint V a b} := by
    intro V hV
    rcases hP V with ⟨a, b, hab⟩ | rfl
    · have h1 := at_iter C σ Φ hL j V a b hab
      have hV' : (B.HPlace.push Φ)^[j] V = V := hV
      rw [hV'] at h1
      obtain ⟨e1, e2⟩ := coord_unique_of_at C V h1 hab
      refine Or.inr (Set.mem_biUnion (x := a) e1 (Set.mem_biUnion (x := b) e2 hab))
    · exact Or.inl rfl
  refine Set.Finite.subset ((Set.finite_singleton P).union
    (hfin.biUnion fun a _ => hfin.biUnion fun b _ => ?_)) hsub
  refine Set.Subsingleton.finite fun V hV V' hV' => ?_
  exact (curvePointPlaceUnique_holds.{0} K F f g C hs V V').1 a b hV hV'

end H
end PadicSections

end
