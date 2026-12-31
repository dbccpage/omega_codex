import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticConstantFunctions.Involution
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticConstantFunctions.OddFunctions

noncomputable section

open Polynomial Classical

namespace PadicSections
namespace K

universe u

theorem exists_odd_uniformizer_of_fixed_place (hPt : PlaceAtSomeChartPoint.{u}) (hUnif : HyperellipticUniformizers.{u}) {K F : Type u} [Field K]
    [IsAlgClosed K] [Field F] [Algebra K F] {f : K[X]} {g : ℕ} (C : KCurve K F f)
    (hs : KSmooth f g) (s : B.ConstantPreservingAut₃ K F)
    (hs2 : ∀ z, s.σ (s.σ z) = z) (hc : ∀ c : K, s.σ (algebraMap K F c) = algebraMap K F c)
    (hx : s.σ C.x = C.x) (hy : s.σ C.y = -C.y) {P : B.HPlace K F} (hP : B.HPlace.push s P = P) :
    ∃ t : F, B.IsUnif P t ∧ s.σ t = -t := by
  obtain ⟨-, u2, -, u4⟩ := hUnif K F f g C hs P
  rcases hPt K F f g C hs P with ⟨a, b, hab⟩ | ⟨w, hw⟩
  · have h1 := at_push_neg_of_involution C s hs2 hc hx hy hab
    rw [hP] at h1
    have hb : b = -b := const_unique_of_valuation_sub_lt_one₃ P hab.2 h1.2
    have hb0 : b = 0 := by
      have : (2 : K) * b = 0 := by linear_combination hb
      exact (mul_eq_zero.1 this).resolve_left hs.2.1
    subst hb0
    exact ⟨C.y, u2 a hab, hy⟩
  · have h1 := secondChart_at_push_neg_of_involution C g s hs2 hc hx hy hw
    rw [hP] at h1
    have hb : w = -w := const_unique_of_valuation_sub_lt_one₃ P hw.2 h1.2
    have hw0 : w = 0 := by
      have : (2 : K) * w = 0 := by linear_combination hb
      exact (mul_eq_zero.1 this).resolve_left hs.2.1
    subst hw0
    exact ⟨C.y / C.x ^ (g + 1), u4 hw, by rw [map_div₀, map_pow, hy, hx]; ring⟩

theorem divisor_push_single₃ {K F : Type u} [Field K] [Field F] [Algebra K F] (s : B.ConstantPreservingAut₃ K F)
    (P : B.HPlace K F) :
    B.HDiv.push s (Finsupp.single P (1 : ℤ)) = Finsupp.single (B.HPlace.push s P) 1 := by
  simp [B.HDiv.push, Finsupp.mapDomain_single]

theorem constantOfOneSimplePole_of (hPt : PlaceAtSomeChartPoint.{u}) (hUnif : HyperellipticUniformizers.{u}) (hEx : CurvePointHasPlace.{u})
    (hUniq : CurvePointPlaceUnique.{u}) (hDeg1 : HyperellipticPlaceDegreeOne.{u}) (hDiv : HyperellipticDivisorExistsUnique.{u}) (hDeg0 : HyperellipticPrincipalDegreeZero.{u}) :
    ConstantOfOneSimplePole.{u} := by
  intro K F _ _ _ _ f g C hs P h hh
  have hdeg : 0 < f.natDegree := by rcases hs.2.2.2 with e | e <;> omega
  obtain ⟨s, hc, hx, hy, hs2⟩ := exists_hyperellipticInvolution C hs.2.2.1 hdeg
  have hConst := hyperellipticPolelessConstant_of hPt hUnif K F f g C hs h
  have hd1 := hDeg1 K F f g C hs
  by_cases hP : B.HPlace.push s P = P
  · have hsym := involution_fixes_of_inL hPt hUnif hEx hUniq hDeg1 hDiv hDeg0 C hs s hs2 hc hx hy
      (D := Finsupp.single P 1) (E := Finsupp.single P 1) le_rfl
      (by rw [divisor_push_single₃, hP]) (fun Bs hBr hBc => by
        rw [divisor_deg_single_one₄ P (hd1 P)]
        have hsub : Bs.erase P ⊆ Bs.filter fun W => (Finsupp.single P (1 : ℤ)) W = 0 :=
          fun W hW => by
            rw [Finset.mem_erase] at hW
            rw [Finset.mem_filter, Finsupp.single_apply, if_neg (Ne.symm hW.1)]
            exact ⟨hW.2, rfl⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.pred_card_le_card_erase (s := Bs) (a := P)
        have h3 := hs.1
        omega) hh
    obtain ⟨t, ht, hσt⟩ := exists_odd_uniformizer_of_fixed_place hPt hUnif C hs s hs2 hc hx hy hP
    apply hConst
    intro V t' ht'
    rw [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero]
    by_cases hV : V = P
    · subst hV
      have h1 := hh V t ht
      rw [Finsupp.single_eq_same] at h1
      have hpos := uniformizer_valuation_pos₃ V ht
      have h2 : V.1.valuation (h * t) ≤ 1 := by
        rw [map_mul]
        calc _ ≤ V.1.valuation t ^ (-1 : ℤ) * V.1.valuation t := by gcongr
          _ = 1 := by rw [zpow_neg_one, inv_mul_cancel₀ hpos.ne']
      have h3 : s.σ (h * t) = -(h * t) := by rw [map_mul, hsym, hσt]; ring
      have h4 := valuation_lt_one_of_odd_of_fixed_place s hs2 hc hs.2.1 hP (hd1 V) ((V.1.valuation_le_one_iff _).1 h2) h3
      have h5 := ht.2 _ h4
      rw [map_mul] at h5
      calc V.1.valuation h = V.1.valuation h * V.1.valuation t * (V.1.valuation t)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
        _ ≤ V.1.valuation t * (V.1.valuation t)⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hpos.ne'
    · have h1 := hh V t' ht'
      rwa [Finsupp.single_apply, if_neg (Ne.symm hV), neg_zero, zpow_zero] at h1
  · set Q := B.HPlace.push s P
    have hnn : ∀ (V W : B.HPlace K F), 0 ≤ (Finsupp.single V (1 : ℤ)) W := fun V W => by
      rw [Finsupp.single_apply]; split_ifs <;> norm_num
    have hsym := involution_fixes_of_inL hPt hUnif hEx hUniq hDeg1 hDiv hDeg0 C hs s hs2 hc hx hy
      (D := Finsupp.single P 1) (E := Finsupp.single P 1 + Finsupp.single Q 1)
      (fun V => by rw [Finsupp.add_apply]; linarith [hnn Q V])
      (fun V => by rw [divisor_push_single₃, Finsupp.add_apply]; linarith [hnn P V])
      (fun Bs hBr hBc => by
        rw [divisor_deg_add₁₆, divisor_deg_single_one₄ P (hd1 P), divisor_deg_single_one₄ Q (hd1 Q)]
        rw [Finset.filter_true_of_mem]
        · have := hs.1; omega
        · intro W hW
          obtain ⟨r, hr⟩ := hBr W hW
          have hfix := push_eq_self_of_branch_place hUniq C hs s hs2 hc hx hy hr
          have hWP : W ≠ P := fun e => by subst e; exact hP hfix
          have hWQ : W ≠ Q := fun e => hWP (B.HPlace.push_injective s (hfix.trans e))
          rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply, if_neg (Ne.symm hWP),
            if_neg (Ne.symm hWQ), add_zero]) hh
    have hh' : B.InL (Finsupp.single Q 1) h := by
      have := inL_push_apply s hh
      rwa [divisor_push_single₃, hsym] at this
    apply hConst
    refine inL_zero_of_disjoint_support (fun V => ?_) hh hh'
    by_cases hV : V = P
    · right; rw [Finsupp.single_apply, if_neg]; rw [hV]; exact hP
    · left; rw [Finsupp.single_apply, if_neg (Ne.symm hV)]

end K
end PadicSections

end
