import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.CentralExtensionLifting

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles

theorem f2_all (hO : OpenSubgroupCupFormIndex) (hX : CentralExtensionSplitsIndexP) {p : ℕ} [Fact p.Prime] {g : ℕ} {Q : Type} [Group Q] [TopologicalSpace Q] [Pf Q] (S : ProPSurfaceGroup p (g + 2) 0 Q)
    {y z : Q} {a b : Multiplicative (ZMod p)} (ha : a ≠ 1) (hb : b ≠ 1) (h : F2P y z a 1) (h' : F2P y z 1 b) (n : ℕ) :
    ∀ (D : Type) [Group D] [Finite D], Nat.card D = n → IsPGroup p D → ∀ u v : D, F2P y z u v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro D _ _ hn hD u v
  rcases subsingleton_or_nontrivial D with hs | hs
  · exact ⟨⊤, trivial, trivial, 1, IsLocallyConstant.const 1, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have := hD.center_nontrivial
  obtain ⟨k, hk, hk'⟩ := (hD.to_subgroup (Subgroup.center D)).nontrivial_iff_card.1 this
  obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center D) p (by rw [hk']; exact dvd_pow_self p hk.ne')
  have hcp : c ^ p = 1 := by rw [← hc]; exact pow_orderOf_eq_one c
  have hle : Subgroup.zpowers (c : D) ≤ Subgroup.center D := Subgroup.zpowers_le.2 c.2
  have hN : (Subgroup.zpowers (c : D)).Normal := ⟨fun x hx d => by
    rw [Subgroup.mem_center_iff.1 (hle hx) d, mul_inv_cancel_right]; exact hx⟩
  let π := QuotientGroup.mk' (Subgroup.zpowers (c : D))
  have hlt : Nat.card (D ⧸ Subgroup.zpowers (c : D)) < n := by
    rw [← hn, Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers (c : D)), Nat.card_zpowers,
      Subgroup.orderOf_coe, hc]
    exact lt_mul_of_one_lt_right Nat.card_pos (Fact.out : p.Prime).one_lt
  obtain ⟨u', v', hu, hv, h2⟩ := f2_lift hO hX S π c hD (QuotientGroup.mk'_surjective _) c.2 (congrArg Subtype.val hcp)
    (QuotientGroup.ker_mk' _) (ih _ hlt _ rfl (hD.to_quotient _) (π u) (π v))
  obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := (QuotientGroup.mk'_eq_mk' _).1 hu
  obtain ⟨_, ⟨j, rfl⟩, rfl⟩ := (QuotientGroup.mk'_eq_mk' _).1 hv
  have hq : ∀ i : ℤ, (c ^ i) ^ p = 1 := fun i => by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hcp, one_zpow]
  exact f2_cen ha hb h h' h2 (c ^ i) (c ^ j) (hq i) (hq j)

theorem thF2 (hK : SurfaceGroupBasicProperties) (hO : OpenSubgroupCupFormIndex) (hX : CentralExtensionSplitsIndexP) : F2 := by
  intro p _ g Q _ _ _ S y z
  obtain ⟨-, -, hZ, hF, -⟩ := hK
  obtain ⟨i1, -, hZ⟩ := hZ p
  obtain ⟨wy, hwy, -⟩ := hZ Q S.pro y
  obtain ⟨wz, hwz, -⟩ := hZ Q S.pro z
  have hc : ∀ w : Multiplicative ℤ_[p] →ₜ* Q, IsClosed (w.toMonoidHom.range : Set Q) := fun w =>
    (isCompact_range w.continuous_toFun).isClosed
  by_cases h1 : y ∈ wz.toMonoidHom.range
  · obtain ⟨s, hs⟩ := h1
    exact Or.inl ⟨wz, s, ofAdd 1, Or.inr hwz, hs.symm, hwz.symm⟩
  by_cases h2 : z ∈ wy.toMonoidHom.range
  · obtain ⟨s, hs⟩ := h2
    exact Or.inl ⟨wy, ofAdd 1, s, Or.inl hwy, hwy.symm, hs.symm⟩
  obtain ⟨O, hy, hz, l, hl, ly, lz⟩ := exists_openSubgroup_separating_character hF S.pro y z _ (hc wz) ⟨_, hwz⟩ h1
  obtain ⟨O', hz', hy', m, hm, mz, my⟩ := exists_openSubgroup_separating_character hF S.pro z y _ (hc wy) ⟨_, hwy⟩ h2
  exact Or.inr fun D _ _ hD u v =>
    f2_all hO hX S ly mz ⟨O, hy, hz, l, hl, rfl, lz⟩ ⟨O', hy', hz', m, hm, my, rfl⟩ _ D rfl hD u v
end ProPGrothendieck.CuspidalExtension
