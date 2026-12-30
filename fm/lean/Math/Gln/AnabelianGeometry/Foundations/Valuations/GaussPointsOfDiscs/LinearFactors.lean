import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPointsOfDiscs.Inverse
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

namespace GaussValuationMembership
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem small_of_norm {V : ValuationSubring F} (h1 : ∀ c, algebraMap Ω F c ∈ V ↔ c ∈ b.O) {x : Ω}
    (hx : ‖b.j x‖ < 1) : V.valuation (algebraMap Ω F x) < 1 := by
  have := vlt h1 (x := x) (x' := 1) one_ne_zero (by rw [map_one, norm_one]; exact hx)
  rwa [map_one, map_one] at this

theorem one_add_small {V : ValuationSubring F} {e z : F} (he : V.valuation (e - 1) < 1) (hz : V.valuation z < 1) :
    V.valuation (e * (1 + z) - 1) < 1 := by
  have hv : V.valuation e = 1 := by
    have := Valuation.map_eq_of_sub_lt V.valuation (x := 1) (y := e) (by rw [map_one]; exact he)
    rwa [map_one] at this
  have e2 : e * (1 + z) - 1 = (e - 1) + e * z := by ring
  rw [e2]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt he ?_)
  rw [map_mul, hv, one_mul]; exact hz

theorem prod_linear_factors_eq_unit_disc_form {f : F} {W : ValuationSubring F} (h : LiesOverGaussPoint₂ b f W) (s : Multiset Ω) :
    ∃ (Q : Polynomial b.O) (e : F), Q.Monic ∧ Q.natDegree = (s.filter (· ∈ b.O)).card ∧
      W.valuation (e - 1) < 1 ∧
      (s.map fun a => f - algebraMap Ω F a).prod =
        algebraMap Ω F (s.map fun a => if a ∈ b.O then (1 : Ω) else -a).prod * Q.eval₂ (ArtinSchreierPicard.up b.O) f * e := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, 1, monic_one, by simp, by simp, by simp⟩
  | cons a s ih =>
    obtain ⟨Q, e, hQ, hd, he, hp⟩ := ih
    by_cases ha : a ∈ b.O
    · refine ⟨Q * (X - C ⟨a, ha⟩), e, hQ.mul (monic_X_sub_C _), ?_, he, ?_⟩
      · rw [hQ.natDegree_mul (monic_X_sub_C _), natDegree_X_sub_C, hd, Multiset.filter_cons_of_pos _ ha,
          Multiset.card_cons]
      · rw [Multiset.map_cons, Multiset.prod_cons, hp, Multiset.map_cons, Multiset.prod_cons, if_pos ha,
          one_mul, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C]
        show _ = _ * (_ * (f - algebraMap Ω F a)) * e
        ring
    · have ha0 : a ≠ 0 := fun h0 => ha (h0 ▸ b.O.zero_mem)
      have hna : ‖b.j a⁻¹‖ < 1 := by
        rw [map_inv₀, norm_inv]
        have h1 : 1 < ‖b.j a‖ := lt_of_not_ge fun hle => ha (norm_le_one_iff.1 hle)
        exact inv_lt_one_of_one_lt₀ h1
      refine ⟨Q, e * (1 + -(algebraMap Ω F a⁻¹ * f)), hQ, ?_, ?_, ?_⟩
      · rw [hd, Multiset.filter_cons_of_neg _ ha]
      · refine one_add_small he ?_
        rw [Valuation.map_neg, map_mul, val1 h, mul_one]
        exact small_of_norm h.1 hna
      · have hA : algebraMap Ω F a ≠ 0 := (_root_.map_ne_zero _).2 ha0
        rw [Multiset.map_cons, Multiset.prod_cons, hp, Multiset.map_cons, Multiset.prod_cons, if_neg ha,
          map_mul, map_neg, map_inv₀]
        field_simp
        ring

theorem prod_linear_factors_eq_disc_form {y : F} {V : ValuationSubring F} (h : LiesOverGaussPoint₂ b y V) (c r : Ω) (hr : r ≠ 0) (s : Multiset Ω) :
    ∃ (Q : Polynomial b.O) (e : F), Q.Monic ∧ (c ∈ s → 0 < Q.natDegree) ∧ V.valuation (e - 1) < 1 ∧
      (s.map fun a => algebraMap Ω F c + algebraMap Ω F r * y - algebraMap Ω F a).prod =
        algebraMap Ω F (s.map fun a => if ‖b.j (c - a)‖ ≤ ‖b.j r‖ then r else c - a).prod *
          Q.eval₂ (ArtinSchreierPicard.up b.O) y * e := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, 1, monic_one, by simp, by simp, by simp⟩
  | cons a s ih =>
    obtain ⟨Q, e, hQ, hd, he, hp⟩ := ih
    by_cases ha : ‖b.j (c - a)‖ ≤ ‖b.j r‖
    · have hr' : 0 < ‖b.j r‖ := norm_pos_iff.2 ((_root_.map_ne_zero _).2 hr)
      have hdO : (c - a) / r ∈ b.O := by
        rw [← norm_le_one_iff, map_div₀, norm_div]; exact (div_le_one hr').2 ha
      refine ⟨Q * (X + C ⟨(c - a) / r, hdO⟩), e, hQ.mul (monic_X_add_C _), ?_, he, ?_⟩
      · intro _; rw [hQ.natDegree_mul (monic_X_add_C _), natDegree_X_add_C]; omega
      · have hR : algebraMap Ω F r ≠ 0 := (_root_.map_ne_zero _).2 hr
        rw [Multiset.map_cons, Multiset.prod_cons, hp, Multiset.map_cons, Multiset.prod_cons, if_pos ha,
          map_mul, eval₂_mul, eval₂_add, eval₂_X, eval₂_C]
        show _ = _ * (_ * (y + algebraMap Ω F ((c - a) / r))) * e
        rw [map_div₀, map_sub]
        field_simp
        ring
    · push_neg at ha
      have hca : c - a ≠ 0 := by
        intro h0; rw [h0, map_zero, norm_zero] at ha; exact absurd ha (not_lt.2 (norm_nonneg _))
      have hn : ‖b.j (r / (c - a))‖ < 1 := by
        rw [map_div₀, norm_div]
        exact (div_lt_one (norm_pos_iff.2 ((_root_.map_ne_zero _).2 hca))).2 ha
      refine ⟨Q, e * (1 + algebraMap Ω F (r / (c - a)) * y), hQ, ?_, ?_, ?_⟩
      · intro hc
        rcases Multiset.mem_cons.1 hc with rfl | hc
        · rw [sub_self, map_zero, norm_zero] at ha; exact absurd ha (not_lt.2 (norm_nonneg _))
        · exact hd hc
      · refine one_add_small he ?_
        rw [map_mul, val1 h, mul_one]
        exact small_of_norm h.1 hn
      · have hC : algebraMap Ω F (c - a) ≠ 0 := (_root_.map_ne_zero _).2 hca
        rw [Multiset.map_cons, Multiset.prod_cons, hp, Multiset.map_cons, Multiset.prod_cons, if_neg (not_le.2 ha),
          map_mul, map_div₀]
        rw [map_sub] at hC ⊢
        field_simp
        ring

end GaussValuationMembership
end PadicSections.G.LocalCurveModels
