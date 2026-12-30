import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.Averaging
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowers.WeightsPermuted

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup
theorem exists_locallyConstant_lift_pGroup {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] (h : AbsoluteGrothendieck.PuncturedLineInertia.Proj p F) {Q : Type} [Group Q] (t : F →* Q) (c : IsLocallyConstant t) (n : ℕ) :
    ∀ (P : Type) [Group P] [Finite P], Nat.card P = n → IsPGroup p P → ∀ r : P →* Q, Function.Surjective r → ∃ s : F →* P, IsLocallyConstant s ∧ ∀ y, r (s y) = t y := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro P _ _ rfl g r o
  by_cases k : r.ker = ⊥
  · let e := MulEquiv.ofBijective r ⟨r.ker_eq_bot_iff.1 k, o⟩
    exact ⟨e.symm.toMonoidHom.comp t, c.comp e.symm, fun y => e.apply_symm_apply _⟩
  obtain ⟨z, z1, z2, z3⟩ := IR.exists_mem_center_of_normal_ne_bot g _ k
  obtain ⟨⟨y, y1⟩, y2⟩ := exists_prime_orderOf_dvd_card' p ((g.to_subgroup (r.ker ⊓ center P)).card_eq_or_dvd.resolve_left fun u => z2 ((card_eq_one.1 u).le ⟨z1, z3⟩))
  have l := zpowers_le.2 y1
  have m : Nat.card (zpowers y) = p := by rw [Nat.card_zpowers, ← y2, orderOf_mk]
  have : (zpowers y).Normal := ⟨fun a u b => by rwa [mem_center_iff.1 (l u).2, mul_inv_cancel_right]⟩
  obtain ⟨s, s1, s2⟩ := ih _ (by
    rw [card_eq_card_quotient_mul_card_subgroup (zpowers y), m]
    exact lt_mul_of_one_lt_right Nat.card_pos (Fact.out : p.Prime).one_lt) (P ⧸ zpowers y) rfl (g.to_quotient _) (QuotientGroup.lift _ r fun a u => (l u).1) fun x => let ⟨a, u⟩ := o x; ⟨a, u⟩
  obtain ⟨s', s3, s4⟩ := h P _ (QuotientGroup.mk' (zpowers y)) ⟨‹_›, g, QuotientGroup.mk'_surjective _, by rw [QuotientGroup.ker_mk']; exact l.trans inf_le_right, by rwa [QuotientGroup.ker_mk']⟩ s s1
  exact ⟨s', s3, fun x => by rw [← s2, ← s4]; rfl⟩
theorem mem_rootsOfUnityFixer_of_pow_mem {p : ℕ} [Fact p.Prime] {g : G0 p} {k : ℕ} (h : g ^ p ^ k ∈ RootsOfUnityFixer p p) : g ∈ RootsOfUnityFixer p p := by
  refine (mem_fixingSubgroup_iff _).2 fun z u => ?_
  obtain ⟨c, e⟩ : ∃ c : ℕ, g z = z ^ c := ⟨_, cyclotomicCharacter.spec p (n := 1) g.toRingEquiv z (by simpa using u)⟩
  have a : ∀ m, (g ^ m) z = z ^ c ^ m := Nat.rec (by simp) fun m i => by rw [pow_succ', AlgEquiv.mul_apply, i, map_pow, e, ← pow_mul, ← pow_succ']
  exact (e.trans (pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff ..).1 (by rw [Nat.cast_pow, ZMod.pow_card_pow])) u)).trans ((a _).symm.trans ((mem_fixingSubgroup_iff _).1 h z u))
theorem complementOverOpenSubgroup_of_inertiaProjective (_ : L1) (pj : InertiaProjective) (ga : ComplementAveraging) : ComplementOverOpenSubgroup := by
  intro p _ E _ _ _ q G c f o e
  have := f.1
  have mo := isOpen_rootsOfUnityFixer (p := p) p (NeZero.ne p)
  obtain ⟨V, v⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (((Set.toFinite (q.ker : Set E)).sdiff (t := {1})).isClosed.isOpen_compl.inter (mo.preimage c)) (by simp)
  have := V.toSubgroup.quotient_finite_of_isOpen V.isOpen
  let π := QuotientGroup.mk' V.toSubgroup
  have su : Function.Surjective π := QuotientGroup.mk'_surjective _
  obtain ⟨P⟩ : Nonempty (Sylow p (E ⧸ V.toSubgroup)) := inferInstance
  let H := P.toSubgroup.comap π
  have ho : IsOpen (H : Set E) := isOpen_mono (H₁ := V.toSubgroup) (fun x u => show π x ∈ P.toSubgroup from (show π x = 1 from (QuotientGroup.eq_one_iff x).2 u).symm ▸ one_mem _) V.isOpen
  have := f.2.2.1.map π su
  have nh : q.ker ≤ H := map_le_iff_le_comap.1 ((f.2.1.map π).le_sylow_of_normal P)
  refine ga p E _ H f ho (by rw [index_comap_of_surjective _ su]; exact P.not_dvd_index) ?_
  obtain ⟨W, w⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ((ho.isClosed_compl.isCompact.image c).isClosed.isOpen_compl.inter (o.inter mo))
    ⟨fun ⟨x, a, b⟩ => a (nh b), one_mem _, one_mem _⟩
  have j := pj p (H.map q ⊔ W.toSubgroup) (isOpen_mono le_sup_right W.isOpen) (sup_le (by
    rintro _ ⟨x, u, rfl⟩
    obtain ⟨k, a⟩ := P.2 ⟨_, u⟩
    exact mem_rootsOfUnityFixer_of_pow_mem (k := k) (map_pow q x _ ▸ (v ((QuotientGroup.eq_one_iff (x ^ p ^ k)).1 (congrArg Subtype.val a))).2)) fun x u => (w u).2.2)
  have i : H.map q ≤ PadicInertiaSubgroup₂ p := (map_le_range ..).trans (e.le.trans inf_le_right)
  rw [show (H.map q ⊔ W.toSubgroup) ⊓ PadicInertiaSubgroup₂ p = H.map q from le_antisymm (fun x u => by
    obtain ⟨a, a1, b, b1, rfl⟩ := mem_sup_of_normal_right.1 u.1
    obtain ⟨y, rfl⟩ := e.ge ⟨(w b1).2.1, (mul_mem_cancel_left (i a1)).1 u.2⟩
    exact mul_mem a1 ⟨y, by_contra fun n => (w b1).1 ⟨y, n, rfl⟩, rfl⟩) (le_inf le_sup_left i)] at j
  have hc := H.isClosed_of_isOpen ho
  have : CompactSpace H := isCompact_iff_compactSpace.1 hc.isCompact
  have : DiscreteTopology (E ⧸ V.toSubgroup) := QuotientGroup.discreteTopology V.isOpen
  let φ : H →* P.toSubgroup := π.subgroupComap _
  have φc : IsLocallyConstant φ := (IsLocallyConstant.iff_continuous _).2 ((QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _)
  let ψ := q.subgroupMap H
  have ψc : Continuous ψ := (c.comp continuous_subtype_val).subtype_mk _
  let r := QuotientGroup.mk' ((q.ker.map π).subgroupOf P.toSubgroup)
  obtain ⟨t, ht⟩ : ∃ t : H.map q →* _, ∀ x, t (ψ x) = r (φ x) :=
    ⟨ψ.liftOfSurjective (q.subgroupMap_surjective H) ⟨r.comp φ, fun x u => (QuotientGroup.eq_one_iff _).2 ⟨x, congrArg Subtype.val u, rfl⟩⟩, fun x => by simp⟩
  obtain ⟨s, s1, s2⟩ := exists_locallyConstant_lift_pGroup j t (fun u => (ψc.isClosedMap.isQuotientMap ψc (q.subgroupMap_surjective H)).isOpen_preimage.1 (by
    convert φc.comp r u using 1
    ext; simp [ht])) _ _ rfl P.2 r (QuotientGroup.mk'_surjective _)
  refine ⟨(φ.eqLocus (s.comp ψ)).map H.subtype, hc.isClosedMap_subtype_val _ (isClosed_eq φc.continuous (s1.comp_continuous ψc).continuous), eq_bot_iff.2 ?_,
    le_antisymm (sup_le (map_subtype_le _) nh) fun x u => ?_⟩
  · rintro _ ⟨⟨x, a, rfl⟩, b⟩
    have : φ x = 1 := a.trans ((congrArg s (Subtype.ext b : ψ x = 1)).trans (map_one s))
    exact by_contra fun n => (v ((QuotientGroup.eq_one_iff x.1).1 (congrArg Subtype.val this))).1 ⟨b, n⟩
  obtain ⟨n, a, b⟩ := QuotientGroup.eq.1 ((s2 _).trans (ht ⟨x, u⟩)).symm
  refine (mul_mem_cancel_right (mem_sup_right a)).1 (mem_sup_left ⟨⟨x, u⟩ * ⟨n, nh a⟩, ?_, rfl⟩)
  change φ _ = s (ψ _)
  rw [map_mul, map_mul, show ψ ⟨n, nh a⟩ = 1 from Subtype.ext a, mul_one, show φ ⟨n, nh a⟩ = (φ ⟨x, u⟩)⁻¹ * s (ψ ⟨x, u⟩) from Subtype.ext b, mul_inv_cancel_left]
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
