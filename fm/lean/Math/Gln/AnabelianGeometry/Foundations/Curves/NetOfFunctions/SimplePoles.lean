import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.ChoiceOfNet
import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.DoubleZero

namespace PadicSections
namespace G

open PadicSections.B

theorem goodNetChoiceExists_holds (k F : Type) [Field k] [Field F] [Algebra k F] (p : ℕ) :
    PadicSections.G.GoodNetChoiceExists k F p := by
  classical
  intro y Z B0 H
  obtain ⟨hFF, hk, -, -, -, hy, hZ, hZB, hB0, hB0ne⟩ := H
  have := hk
  obtain ⟨⟨ga, hga⟩, hunif, hdiv, -, hinf, hdeg1, -⟩ := PadicSections.V.CBaseT_base k F hFF
  obtain ⟨V0, hV0⟩ : ∃ V, B0 V ≠ 0 := by
    by_contra h; push Not at h; exact hB0ne (Finsupp.ext h)
  have hB1 : B0 V0 = 1 := le_antisymm (hB0.2 V0) (by have := hB0.1 V0; simp at this; omega)
  have hZ0 : Z V0 = 0 := (hZB V0).resolve_right hV0
  have hdy : KaehlerDifferential.D k F y ≠ 0 :=
    kaehlerDifferential_ne_zero_of_simple_pole hFF hy (P := V0) (by simp [hB1, hZ0])
  obtain ⟨T0, hT0⟩ := exists_finset_divisor_sub_const_le_one hFF y hdy
  have hyreg : ∀ V : HPlace k F, B0 V = 0 → y ∈ V.1 := by
    intro V hV
    obtain ⟨t, ht⟩ := hunif V
    apply (V.1.valuation_le_one_iff y).1
    rw [hy V t ht, ← zpow_zero (V.1.valuation t)]
    exact (Y.valuation_unif_zpow_le_iff₆ ht).2 (by simp [hV]; exact hZ V)
  have hyc : ∀ c : k, y - algebraMap k F c ≠ 0 := by
    intro c h0
    have hyV : y ∈ V0.1 := by
      rw [sub_eq_zero.1 h0]; exact V0.2.1 c
    obtain ⟨t, ht⟩ := hunif V0
    have h1 := (V0.1.valuation_le_one_iff y).2 hyV
    rw [hy V0 t ht, ← zpow_zero (V0.1.valuation t)] at h1
    have := (Y.valuation_unif_zpow_le_iff₆ ht).1 h1
    simp [hB1, hZ0] at this
  have hyord : ∀ V : HPlace k F, B0 V = 0 → V ∉ T0 →
      ∃ (c : k) (E : HDiv k F), IsDivOf k F (y - algebraMap k F c) E ∧ E V = 1 := by
    intro V hV hVT
    obtain ⟨c, hc⟩ := exists_const_one_le_divisor_sub hFF V (hyreg V hV)
    obtain ⟨E, hE⟩ := hdiv _ (hyc c)
    exact ⟨c, E, hE, le_antisymm (hT0 V hVT c E hE) (hc E hE)⟩
  obtain ⟨d, hd, hdp⟩ := Nat.exists_infinite_primes (2 * ga + 2 + (HDiv.deg B0).toNat)
  have hcompl : ((↑(B0.support ∪ T0) : Set (HPlace k F))ᶜ).Infinite :=
    (Finset.finite_toSet _).infinite_compl
  obtain ⟨S, hSsub, hScard⟩ := hcompl.exists_subset_card_eq d
  have hSoff : ∀ V ∈ S, B0 V = 0 ∧ V ∉ T0 := by
    intro V hV
    have := hSsub hV
    simp only [Set.mem_compl_iff, Finset.coe_union, Set.mem_union, Finset.mem_coe,
      Finsupp.mem_support_iff, not_or, not_not] at this
    exact this
  obtain ⟨g, hgin, hgout, hg2⟩ := exists_simple_poles_no_double_value hFF ga hga S T0 (by omega)
  have hWa : ∀ V, ReducedDivisorOfSupport S V = if V ∈ S then 1 else 0 := reducedDivisorOfSupport_apply S
  obtain ⟨P0, hP0⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hgout P0 hP0 (fun V t ht => by rw [map_zero]; exact zero_le)
  obtain ⟨Hg, hHg⟩ := hdiv g hg0
  obtain ⟨hpole, hreg⟩ := divisor_eq_neg_one_on_and_nonneg_off hunif hHg hgin hgout
  have hdW : (ReducedDivisorOfSupport S).deg = d := by rw [deg_reducedDivisorOfSupport hFF S, hScard]
  have hdB : 0 < HDiv.deg B0 := by
    rcases (Y.divisor_deg_nonneg_of_effective₂ hB0.1).lt_or_eq with h | h
    · exact h
    · exact absurd (Y.divisor_eq_zero_of_nonneg_of_deg_eq_zero₈ hdeg1 hB0.1 h.symm) hB0ne
  have hWnn : ∀ V, 0 ≤ ReducedDivisorOfSupport S V ∧ ReducedDivisorOfSupport S V ≤ 1 := by
    intro V; rw [hWa]; split_ifs <;> omega
  have hdisj : ∀ V, B0 V = 0 ∨ ReducedDivisorOfSupport S V = 0 := by
    intro V
    by_cases hV : V ∈ S
    · exact Or.inl (hSoff V hV).1
    · exact Or.inr (by rw [hWa, if_neg hV])
  refine ⟨g, ReducedDivisorOfSupport S, ⟨fun V => (hWnn V).1, fun V => (hWnn V).2⟩, ?_, hdisj, ?_, ?_, ?_, ?_⟩
  · intro h0
    have := hWa P0
    rw [h0, if_pos hP0] at this
    simp at this
  · rw [hdW]
    obtain ⟨n, hn⟩ : ∃ n : ℕ, HDiv.deg B0 = n := ⟨_, (Int.toNat_of_nonneg hdB.le).symm⟩
    rw [hn] at hdB ⊢
    rw [hn] at hd
    simp only [Int.toNat_natCast] at hd
    have hcop : Nat.Coprime d n := (Nat.Prime.coprime_iff_not_dvd hdp).2 (fun h => by
      have := Nat.le_of_dvd (by omega) h; omega)
    rw [Int.gcd_natCast_natCast]; exact hcop
  · refine ⟨Hg + ReducedDivisorOfSupport S, by rw [add_sub_cancel_right]; exact hHg, fun V => ?_, fun V => ?_⟩
    · by_cases hV : V ∈ S
      · simp only [Finsupp.add_apply, hpole V hV, hWa, if_pos hV, Finsupp.coe_zero, Pi.zero_apply]
        omega
      · have := hreg V hV
        simp only [Finsupp.add_apply, hWa, if_neg hV, Finsupp.coe_zero, Pi.zero_apply]
        omega
    · by_cases hV : V ∈ S
      · left; simp only [Finsupp.add_apply, hpole V hV, hWa, if_pos hV]; omega
      · right; rw [hWa, if_neg hV]
  · intro w hw
    have hwS : w ∈ S := by by_contra h; rw [hWa, if_neg h] at hw; exact hw rfl
    exact hyord w (hSoff w hwS).1 (hSoff w hwS).2
  · intro x
    by_cases hx : (B0 + ReducedDivisorOfSupport S) x = 0
    · have hx' := hx
      rw [Finsupp.add_apply] at hx'
      have hBx : B0 x = 0 := by have h1 := hB0.1 x; have h2 := (hWnn x).1; simp at h1; omega
      have hxS : x ∉ S := fun h => by rw [hWa, if_pos h] at hx'; omega
      by_cases hxT : x ∈ T0
      · have hgx : g ∈ x.1 := by
          obtain ⟨t, ht⟩ := hunif x
          apply (x.1.valuation_le_one_iff g).1
          rw [hHg x t ht, ← zpow_zero (x.1.valuation t)]
          exact (Y.valuation_unif_zpow_le_iff₆ ht).2 (hreg x hxS)
        obtain ⟨c, hc⟩ := exists_const_one_le_divisor_sub hFF x hgx
        have hgc : g - algebraMap k F c ≠ 0 := fun h0 =>
          hg2 x hxT c (by rw [h0]; intro V t ht; rw [map_zero]; exact zero_le)
        obtain ⟨R, hR⟩ := hdiv _ hgc
        have hR1 : R x = 1 := le_antisymm (by
          by_contra h; exact hg2 x hxT c (inL_sub_single_two_of_double_zero S hgin hxS c hR (by omega))) (hc R hR)
        refine ⟨![-c, 0, 1], R + (B0 + ReducedDivisorOfSupport S), ?_, ?_⟩
        · unfold IsNetMember; rw [add_sub_cancel_right]
          convert hR using 2
          simp; ring
        · rw [Finsupp.add_apply, hx, hR1]; rfl
      · obtain ⟨c, E, hE, hE1⟩ := hyord x hBx hxT
        refine ⟨![-c, 1, 0], E + (B0 + ReducedDivisorOfSupport S), ?_, ?_⟩
        · unfold IsNetMember; rw [add_sub_cancel_right]
          convert hE using 2
          simp; ring
        · rw [Finsupp.add_apply, hx, hE1]; rfl
    · refine ⟨![1, 0, 0], B0 + ReducedDivisorOfSupport S, ?_, ?_⟩
      · unfold IsNetMember; rw [sub_self]; intro V t ht; simp
      · rw [Finsupp.add_apply] at hx ⊢
        have := hB0.1 x; have := hB0.2 x; have := hWnn x; have := hdisj x
        simp at *; omega

end G
end PadicSections
