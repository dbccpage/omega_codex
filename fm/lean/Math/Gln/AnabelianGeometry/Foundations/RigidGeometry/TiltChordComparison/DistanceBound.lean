import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltChordComparison.FromFiltration
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem approximateHom_norm_sub_le_max {S₀ S₁ : Type} [NormedCommRing S₀] [NormedCommRing S₁] [IsUltrametricDist S₁] {s : S₀ → S₁} {ρ : ℝ}
    (hs : IsApproximateHom s ρ) {x y : S₀} (hx : ‖x‖ ≤ 1) (hy : ‖y - x‖ ≤ 1) : ‖s y - s x‖ ≤ max ‖y - x‖ ρ := by
  have h1 := (hs.2 x (y - x) hx hy).2.1
  have h2 := (hs.2 (y - x) x hy hx).1
  rw [add_sub_cancel] at h1
  have e : s y - s x = (s y - s x - s (y - x)) + s (y - x) := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1.trans (le_max_right _ _)) h2)

theorem tiltMapFlatCoefficients_holds (hN1 : N1) : TiltMapFlatCoefficients := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U w n δ u u' hρδ hδ hu hu' hw hc
  have := S.C.toCe.um.1
  have hUu := U.C.toCe.um.1
  have hBu : IsUltrametricDist B := Y.tt.1.ul.1.1
  have hNh : IsApproximateHom Y.fl ρ := Y.tt.1.ul.2.2.2.1
  have hN := hN1 S.K S.C.toCe
  have hNU := hN1 U.K U.C.toCe
  have hρpos : 0 < ρ := lt_of_lt_of_le (inv_pos.2 (Nat.cast_pos.2 (Fact.out : l.Prime).pos)) P.ul.2.2.1
  have hρ0 : 0 ≤ ρ := hρpos.le
  have hδ0 : 0 ≤ δ := hρ0.trans hρδ
  obtain ⟨t, -, ht1, htδ, hcl⟩ := ((hN.2.2 δ hδ0).1 _).1 hw
  have hv : U1 (1 + t) := by
    show ‖1 + t - 1‖ < 1
    rwa [add_sub_cancel_left]
  have hun : ‖u‖ ≤ 1 := norm_le_one_of_u1 S.C.toCe hu
  have huv : U1 (u * (1 + t)) := principalUnit_mul₅ S.C.toCe hu hv
  have hat : S.at w n = S.C.toCe.cl (u * (1 + t)) := by
    rw [((hN.2.1) u (1 + t) (isUnit_of_principalUnit₃ hN1 S.C.toCe hu) (isUnit_of_principalUnit₃ hN1 S.C.toCe hv)).1, ← hcl]
    abel
  have hc1 : ∀ j i, ‖S.C.co (u * (1 + t)) j i‖ ≤ 1 := norm_coeff_le_one_of_norm_le_one S.C (norm_le_one_of_u1 S.C.toCe huv)
  obtain ⟨U3, hU3⟩ : ∃ x, U.C.co x = fun j i => if ‖S.C.co (u * (1 + t)) j i‖ ≤ ρ then 0 else Y.fl (S.C.co (u * (1 + t)) j i) := by
    refine (U.C.rg _).2 ⟨⟨1, fun j i => ?_⟩, fun j => ?_⟩
    · try dsimp only
      split_ifs
      · simp
      · exact ((hNh.2 _ 0 (hc1 j i) (by simp)).1).trans (max_le (hc1 j i) P.ul.2.2.2.1.le)
    · refine tendsto_const_nhds.congr' ?_
      have ht := ((S.C.rg (S.C.co (u * (1 + t)))).1 ⟨_, rfl⟩).2 j
      have ht2 : ∀ᶠ i in atBot, ‖S.C.co (u * (1 + t)) j i‖ ≤ ρ := by
        have h3 := ht.norm
        rw [norm_zero] at h3
        exact (h3.eventually (ge_mem_nhds hρpos))
      exact ht2.mono fun i hi => by (try dsimp only); rw [if_pos hi]
  have hL : U.C.toCe.at (U.ψ w) n - U.C.toCe.cl U3 ∈ U.C.toCe.G ρ := by
    refine U.xt.2.2.2.1 w n (u * (1 + t)) U3 huv hat fun j i => ?_
    rw [hU3]
    try dsimp only
    split_ifs with h
    · rw [zero_sub, norm_neg]; exact ((hNh.2 _ 0 (hc1 j i) (by simp)).1).trans (max_le h le_rfl)
    · rw [sub_self, norm_zero]; exact hρ0
  have hUu' : ‖U3 - u'‖ ≤ δ := by
    refine (U.C.nr _ δ hδ0).2 fun j i => ?_
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, hU3]
    try dsimp only
    have e1 : ‖(if ‖S.C.co (u * (1 + t)) j i‖ ≤ ρ then 0 else Y.fl (S.C.co (u * (1 + t)) j i)) - Y.fl (S.C.co (u * (1 + t)) j i)‖ ≤ ρ := by
      split_ifs with h
      · rw [zero_sub, norm_neg]; exact ((hNh.2 _ 0 (hc1 j i) (by simp)).1).trans (max_le h le_rfl)
      · rw [sub_self, norm_zero]; exact hρ0
    have hd : ‖S.C.co (u * (1 + t)) j i - S.C.co u j i‖ ≤ δ := by
      have e3 : S.C.co (u * (1 + t)) j i - S.C.co u j i = S.C.co (u * t) j i := by
        rw [show u * t = u * (1 + t) - u by ring, map_sub]; rfl
      rw [e3]
      exact (S.C.nr _ δ hδ0).1 ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hun).trans htδ)) j i
    have e2 : ‖Y.fl (S.C.co (u * (1 + t)) j i) - Y.fl (S.C.co u j i)‖ ≤ δ :=
      (approximateHom_norm_sub_le_max hNh (norm_coeff_le_one_of_norm_le_one S.C hun j i) (hd.trans hδ.le)).trans (max_le hd hρδ)
    have e4 : ‖Y.fl (S.C.co u j i) - U.C.co u' j i‖ ≤ δ := by rw [norm_sub_rev]; exact hc j i
    have e5 : (if ‖S.C.co (u * (1 + t)) j i‖ ≤ ρ then 0 else Y.fl (S.C.co (u * (1 + t)) j i)) - U.C.co u' j i =
        ((if ‖S.C.co (u * (1 + t)) j i‖ ≤ ρ then 0 else Y.fl (S.C.co (u * (1 + t)) j i)) - Y.fl (S.C.co (u * (1 + t)) j i)) +
        ((Y.fl (S.C.co (u * (1 + t)) j i) - Y.fl (S.C.co u j i)) + (Y.fl (S.C.co u j i) - U.C.co u' j i)) := by ring
    rw [e5]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (e1.trans hρδ)
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le e2 e4)))
  obtain ⟨v', hv'1, huv', -⟩ := hNU.1 u' hu'
  have hv'U : U1 v' := lt_of_le_of_lt hv'1 hu'
  have hv'n : ‖v'‖ ≤ 1 := norm_le_one_of_u1 U.C.toCe hv'U
  have hm1 : ‖U3 * v' - 1‖ ≤ δ := by
    have e : U3 * v' - 1 = (U3 - u') * v' := by rw [sub_mul, huv']
    rw [e]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hv'n).trans hUu')
  have hm : U1 (U3 * v') := lt_of_le_of_lt hm1 hδ
  have hU3e : U3 = (U3 * v') * u' := by rw [mul_assoc, mul_comm v', huv', mul_one]
  have hcl3 : U.C.toCe.cl U3 - U.C.toCe.cl u' = U.C.toCe.cl (U3 * v') := by
    conv_lhs => rw [hU3e]
    rw [((hNU.2.1) (U3 * v') u' (isUnit_of_principalUnit₃ hN1 U.C.toCe hm) (isUnit_of_principalUnit₃ hN1 U.C.toCe hu')).1]
    abel
  have hG : U.C.toCe.cl (U3 * v') ∈ U.C.toCe.G δ := AddSubgroup.subset_closure ⟨U3 * v', ⟨hm, hm1⟩, rfl⟩
  rw [← hcl3] at hG
  have h6 := add_mem (ringClassFiltration_mono U.C.toCe hρδ hL) hG
  rwa [sub_add_sub_cancel] at h6

end PadicSections.G.LocalCurveModels
