import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.IntermediateStatements
namespace AbsoluteGrothendieck.InertiaProjectiveLifting.CentralGaschutzEmbedding
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.InertiaProjectiveLifting

theorem isLocallyConstant_of_trivial_on_openSubgroup {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group X]
    (f : G →* X) (V : Subgroup G) (hV : IsOpen (V : Set G)) (h : ∀ v ∈ V, f v = 1) :
    IsLocallyConstant f := by
  refine (IsLocallyConstant.iff_exists_open f).2 fun x => ⟨(fun y => x⁻¹ * y) ⁻¹' (V : Set G),
    hV.preimage (continuous_const.mul continuous_id), by simp [one_mem], fun y hy => ?_⟩
  have h1 := h _ hy
  rw [map_mul, map_inv] at h1
  exact (inv_mul_eq_one.1 h1).symm

theorem isOpen_ker_of_isLocallyConstant {G X : Type*} [Group G] [TopologicalSpace G] [Group X]
    (f : G →* X) (hf : IsLocallyConstant f) : IsOpen (f.ker : Set G) :=
  hf.isOpen_fiber 1

variable (p : ℕ) [Fact p.Prime]

theorem lifts_of_bijective (H : Subgroup (padicInertiaSubgroup p)) {P' P : Type} [Group P'] [Group P] (q : P' →* P)
    (hq : Function.Bijective q) : Lifts p H q := by
  intro φ hφ
  refine ⟨((MulEquiv.ofBijective q hq).symm.toMonoidHom).comp φ,
    hφ.comp (MulEquiv.ofBijective q hq).symm, fun h => ?_⟩
  exact (MulEquiv.ofBijective q hq).apply_symm_apply (φ h)

theorem lifts_of_lifts_quotient (H : Subgroup (padicInertiaSubgroup p)) {P' P : Type} [Group P'] [Group P] (q : P' →* P)
    (Z : Subgroup P') [Z.Normal] (hZ : ∀ z ∈ Z, q z = 1)
    (h1 : Lifts p H (QuotientGroup.lift Z q hZ)) (h2 : Lifts p H (QuotientGroup.mk' Z)) :
    Lifts p H q := by
  intro φ hφ
  obtain ⟨φ1, h1c, h1e⟩ := h1 φ hφ
  obtain ⟨φ2, h2c, h2e⟩ := h2 φ1 h1c
  refine ⟨φ2, h2c, fun h => ?_⟩
  have h3 := h1e h
  rw [← h2e h] at h3
  exact h3

theorem exists_lift_of_lifts_restrict_comap (H : Subgroup (padicInertiaSubgroup p)) {P' P : Type} [Group P'] [Group P] (q : P' →* P)
    (φ : H →* P) (hφ : IsLocallyConstant φ) (R : Subgroup P) (hR : ∀ h, φ h ∈ R)
    (hL : Lifts p H (q.subgroupComap R)) :
    ∃ φ' : H →* P', IsLocallyConstant φ' ∧ ∀ h, q (φ' h) = φ h := by
  have hc : IsLocallyConstant (φ.codRestrict R hR) :=
    IsLocallyConstant.desc _ (Subtype.val : R → P) hφ Subtype.val_injective
  obtain ⟨φ1, h1c, h1e⟩ := hL _ hc
  refine ⟨(R.comap q).subtype.comp φ1, h1c.comp Subtype.val, fun h => ?_⟩
  have h3 := congrArg Subtype.val (h1e h)
  exact h3

theorem exists_central_orderOf_eq_prime_mem_normal {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) (N : Subgroup G)
    [N.Normal] (hN : N ≠ ⊥) : ∃ z ∈ N, orderOf z = p ∧ ∀ g : G, g * z = z * g := by
  have hNp : IsPGroup p N := hG.to_subgroup N
  have hnt : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).2 hN
  have dvd : p ∣ Nat.card N := by
    obtain ⟨n, hn0, hn⟩ := hNp.nontrivial_iff_card.mp hnt
    exact hn.symm ▸ dvd_pow_self _ (ne_of_gt hn0)
  have h1 : (1 : N) ∈ MulAction.fixedPoints (ConjAct G) N := fun g => smul_one g
  obtain ⟨b, hb, hb1⟩ :=
    (hG.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point N dvd h1
  have hbc : ∀ g : G, g * (b : G) = b * g := by
    intro g
    have h2 := congrArg Subtype.val (hb (ConjAct.toConjAct g))
    rw [ConjAct.Subgroup.val_conj_smul, ConjAct.toConjAct_smul] at h2
    exact mul_inv_eq_iff_eq_mul.1 h2
  let C : Subgroup G := N ⊓ Subgroup.center G
  have hbC : (b : G) ∈ C := ⟨b.2, Subgroup.mem_center_iff.2 hbc⟩
  have hCp : IsPGroup p C := hG.to_subgroup C
  have hCnt : Nontrivial C := ⟨⟨⟨b, hbC⟩, 1, fun h => hb1 (Subtype.ext (congrArg Subtype.val h).symm)⟩⟩
  have dvdC : p ∣ Nat.card C := by
    obtain ⟨n, hn0, hn⟩ := hCp.nontrivial_iff_card.mp hCnt
    exact hn.symm ▸ dvd_pow_self _ (ne_of_gt hn0)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := C) p dvdC
  refine ⟨x, x.2.1, by rw [← hx, Subgroup.orderOf_coe], fun g => ?_⟩
  exact Subgroup.mem_center_iff.1 x.2.2 g

end AbsoluteGrothendieck.InertiaProjectiveLifting.CentralGaschutzEmbedding
