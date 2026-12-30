import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFieldSteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup Pointwise

theorem mul_pow_mul_inv_pow_mem {E : Type} [Group E] {S : Subgroup E} {s y : E} (hs : s ∈ S) (hy : y ∈ normalizer (S : Set E)) (m : ℕ) :
    (s * y) ^ m * (y ^ m)⁻¹ ∈ S := by
  induction m with
  | zero => simp
  | succ m ih =>
    have : (s * y) ^ (m + 1) * (y ^ (m + 1))⁻¹ = s * (y * ((s * y) ^ m * (y ^ m)⁻¹) * y⁻¹) := by
      rw [pow_succ', pow_succ' y]; simp only [mul_inv_rev, mul_assoc]
    rw [this]
    exact mul_mem hs ((mem_normalizer_iff.1 hy _).1 ih)

theorem complementNormalizerExtension_holds : ComplementNormalizerExtension := by
  intro p _ E _ _ _ N S e hN hS hSN he hθ
  have hp : p.Prime := Fact.out
  refine eq_bot_iff.2 fun n ⟨hn, hnN⟩ => hSN.le ⟨?_, hnN⟩
  by_contra hnS
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (U := (fun v => n * v) ⁻¹' (S : Set E)ᶜ) (hS.isOpen_compl.preimage (continuous_const_mul n)) (by simpa using hnS)
  have : Finite (E ⧸ V.toSubgroup) := quotient_finite_of_isOpen _ V.isOpen
  obtain ⟨a, m, hm, hc⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.card_pos (α := E ⧸ V.toSubgroup)).ne' p hp.ne_one
  obtain ⟨θ, h1, h2, h3⟩ := hθ a
  obtain ⟨g, ⟨hg1, hg2⟩, hg⟩ := mem_closure_iff.1 hn ((fun v => n⁻¹ * v) ⁻¹' (V : Set E) ∩ {x | θ x = 1})
    ((V.isOpen.preimage (continuous_const_mul _)).inter (h1.isOpen_fiber 1)) ⟨by simp, h3 (mem_sup_right hnN)⟩
  rw [coe_mul_of_right_le_normalizer_left _ _ (zpowers_le.2 he)] at hg
  obtain ⟨s, hs, _, ⟨i, rfl⟩, rfl⟩ := hg
  have hs1 : θ s = 1 := h3 (mem_sup_left hs)
  have hi : ((p ^ a : ℕ) : ℤ) ∣ i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have : θ (s * e ^ i) = 1 := hg2
    rw [map_mul, hs1, one_mul, map_zpow, h2, ← ofAdd_zsmul] at this
    simpa using this
  obtain ⟨j, rfl⟩ := hi
  set y := e ^ (((p ^ a : ℕ) : ℤ) * j) with hy
  let π := QuotientGroup.mk' V.toSubgroup
  have h4 : π (y ^ m) = 1 := by
    rw [hy, mul_comm, zpow_mul, zpow_natCast, ← pow_mul, ← hc, map_pow, pow_card_eq_one']
  have h5 : π n = π (s * y) := QuotientGroup.eq.2 hg1
  have h6 : π (n ^ m) ∈ S.map π := ⟨_, mul_pow_mul_inv_pow_mem hs (zpow_mem he _) m, by
    rw [map_mul, map_inv, h4, map_pow, map_pow, h5, inv_one, mul_one]⟩
  obtain ⟨k, hk⟩ := hN.2.1 ⟨n, hnN⟩
  have hk' : n ^ p ^ k = 1 := congrArg Subtype.val hk
  obtain ⟨c, hc⟩ := exists_pow_eq_self_of_coprime (x := n) (n := m)
    (((hp.coprime_iff_not_dvd.2 hm).symm.pow_right k).coprime_dvd_right (orderOf_dvd_of_pow_eq_one hk'))
  have h7 : π n ∈ S.map π := by rw [← hc, map_pow]; exact pow_mem h6 c
  obtain ⟨t, ht, h8⟩ := h7
  have h9 := hV (QuotientGroup.eq.1 h8.symm : n⁻¹ * t ∈ V.toSubgroup)
  exact h9 (by simpa using ht)
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
