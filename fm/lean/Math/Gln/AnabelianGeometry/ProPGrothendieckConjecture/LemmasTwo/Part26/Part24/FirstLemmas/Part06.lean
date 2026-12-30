import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part07.Lemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part07.Lemmas.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.FirstLemmas.Part19

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open ProPGrothendieck.CurveTowers Multiplicative
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition)
open ProPGrothendieck.MotivicMarkedExtensions.T1.G (HasOrderPrimeToP StabilisesSubgroupJointly IsTameStep mem_hm_iff_continuous_additive inv_apply_mem_openSubgroup_of_pq exists_coprime_pow_trivial_on_pGroup_quotients not_dvd_index_of_sup_zpowers_eq_top exists_zmod_character_trivial_on_proper_closed coe_sup_eq_mul_of_conj_mem)
variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {c : MulAut X.P}
theorem exists_automorphisms_Ta_closure {S O : OpenSubgroup X.P} (t : IsTameStep p c S.toSubgroup O.toSubgroup) : ∃ (κ : MulAut O.toSubgroup) (f : S.toSubgroup →* MulAut O.toSubgroup), (∀ y, (κ y).1 = c y) ∧ (∀ s y, (f s y).1 = s * y * s.1⁻¹) ∧
    OuterActionOrderPrimeToP p (Subgroup.closure (f.range ∪ {κ} : Set (MulAut O.toSubgroup))) := by
  obtain ⟨pq, cs, co, le, ix⟩ := t
  obtain ⟨a, b, sf⟩ := X.sq.2 O p hp.out
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  obtain ⟨κ, hκ⟩ : ∃ κ : MulAut O.toSubgroup, ∀ y, (κ y).1 = c y := ⟨⟨⟨fun y => ⟨c y, (co _ y.2).1⟩, fun y => ⟨c⁻¹ y, inv_apply_mem_openSubgroup_of_pq pq O (fun d o => (co d o).1) _ y.2⟩, fun y => Subtype.ext (c.symm_apply_apply y), fun y => Subtype.ext (c.apply_symm_apply y)⟩,
    fun x y => Subtype.ext (map_mul c x.1 y.1)⟩, fun _ => rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : S.toSubgroup →* MulAut O.toSubgroup, ∀ s y, (f s y).1 = s * y * s.1⁻¹ := ⟨O.toSubgroup.normalizerMonoidHom.comp (Subgroup.inclusion fun s o y => ⟨fun u => (co y u).2 s o, fun u => by simpa [mul_assoc] using (co _ u).2 _ (inv_mem o)⟩), fun _ _ => rfl⟩
  have kp (n : ℕ) : ∀ y, ((κ ^ n) y).1 = (c ^ n) y := n.rec (fun _ => rfl) fun n i y => by rw [pow_succ, pow_succ, MulAut.mul_apply, i, hκ]; rfl
  have ck : Continuous κ := continuous_induced_rng.2 ((pq.1.comp continuous_subtype_val).congr fun y => (hκ y).symm)
  obtain ⟨n, n0, hn⟩ := exists_coprime_pow_trivial_on_pGroup_quotients sf κ ck fun W => (pq.2 ⟨W.toSubgroup.map O.toSubgroup.subtype, O.isOpen.isOpenMap_subtype_val _ W.isOpen⟩).imp fun n o => ⟨o.1, fun y =>
    (Subgroup.mem_map_iff_mem O.toSubgroup.subtype_injective).1 (show ((κ ^ n) y).1 * y.1⁻¹ ∈ W.toSubgroup.map O.toSubgroup.subtype from kp n y ▸ o.2 y)⟩
  obtain ⟨A, hA⟩ : ∃ A, A = Subgroup.closure (f.range ∪ {κ} : Set _) := ⟨_, rfl⟩
  have hB := hA
  rw [Subgroup.closure_union, Subgroup.closure_eq, ← Subgroup.zpowers_eq_closure] at hB
  have fa : f.range ≤ A := hB ▸ le_sup_left
  have ka : κ ∈ A := hA ▸ Subgroup.subset_closure (.inr rfl)
  have ca : ∀ e ∈ A, Continuous e := fun e o => Subgroup.closure_induction (k := f.range ∪ {κ}) (p := fun e _ => Continuous e) (by
    rintro _ (⟨s, rfl⟩ | rfl)
    exacts [continuous_induced_rng.2 (((continuous_subtype_val.const_mul s.1).mul_const s.1⁻¹).congr fun y => (hf s y).symm), ck]) continuous_id (fun _ _ _ _ => .comp) (fun e _ u => Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) u) (hA ▸ o)
  have : (f.range.subgroupOf A).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer fa).2 (hB ▸ sup_le Subgroup.le_normalizer ((Subgroup.zpowers_le ..).2 fun e => by
    have k (s s' : S.toSubgroup) (u : s'.1 = c s) : f s' = κ * f s * κ⁻¹ := eq_mul_inv_of_mul_eq (MulEquiv.ext fun y => Subtype.ext (by simp [hf, hκ, u]))
    exact ⟨fun ⟨s, u⟩ => ⟨_, u ▸ k s ⟨_, (cs _ s.2).1⟩ rfl⟩, fun ⟨s, u⟩ => ⟨_, by simpa using (k ⟨_, inv_apply_mem_openSubgroup_of_pq pq S (fun d o => (cs d o).1) _ s.2⟩ s (by simp)).symm.trans u⟩⟩))
  have i (B : Subgroup A) (k : ∀ e : A, (∃ u, ∀ y, e.1 y * (u * y * u⁻¹)⁻¹ ∈ ProPQuotientKernel p ⊤) → e ∈ B) : ¬ p ∣ B.index := by
    refine not_dvd_index_of_sup_zpowers_eq_top (f.range.subgroupOf A) B ⟨κ, ka⟩ (Subgroup.map_injective A.subtype_injective ?_) (k _ ⟨1, fun y => ⟨⟨_, trivial⟩, Subgroup.mem_sInf.2 fun U ⟨u, v, j, w⟩ => ?_, rfl⟩⟩) n0 fun o => ix (o.trans ?_)
    · rw [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le fa, MonoidHom.map_zpowers, ← MonoidHom.range_eq_map, A.range_subtype]; exact hB.symm
    · have := Nat.finite_of_card_ne_zero (w.trans_ne (pow_ne_zero j (NeZero.ne p)))
      have := QuotientGroup.discreteTopology u
      let r := (QuotientGroup.mk' U).comp Subgroup.topEquiv.symm.toMonoidHom
      exact (QuotientGroup.eq_one_iff _).1 (show r ((κ ^ n) y * (1 * y * 1⁻¹)⁻¹) = 1 by simp [hn _ (.of_card w) r ((IsLocallyConstant.iff_continuous r).2 (QuotientGroup.continuous_mk.comp (continuous_id.subtype_mk _)))])
    have : f.range.subgroupOf A = (f.codRestrict A fun s => fa ⟨s, rfl⟩).range := Subgroup.ext fun e => exists_congr fun s => by rw [Subtype.ext_iff]; rfl
    rw [this, ← Subgroup.index_comap]
    exact Subgroup.index_dvd_of_le fun s o => k _ ⟨⟨s, o⟩, fun y => (congrArg (· ∈ ProPQuotientKernel p ⊤) (mul_inv_eq_one.2 (Subtype.ext (hf s y) : f s y = ⟨s, o⟩ * y * ⟨s, o⟩⁻¹))).mpr (one_mem _)⟩
  exact ⟨κ, f, hκ, hf, hA ▸ ⟨ca, fun B k => i B fun e => (k e).2⟩⟩
theorem Pq_mem_of_map_mem_closed (h : HasOrderPrimeToP p c) {N : Subgroup X.P} (n : IsClosed (N : Set X.P)) (k : ∀ d ∈ N, c d ∈ N) {d} (m : c d ∈ N) : d ∈ N := by_contra fun o => by
  obtain ⟨W, w⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (n.isOpen_compl.preimage (continuous_mul_const d)) (by simpa using o)
  obtain ⟨_ | j, a, b⟩ := h.2 W.toOpenSubgroup
  · simp at a
  have (j : ℕ) : (c ^ j) (c d) ∈ N := j.rec m fun j i => pow_succ' c j ▸ k _ i
  exact w (b d) (by simpa [pow_succ] using this j)
theorem exists_homClass_extension_over_complement {U V N : Subgroup X.P} (h : V ≤ U) (o : IsOpen (V : Set X.P)) (n : ∀ d ∈ N, ∀ s ∈ U, s * d * s⁻¹ ∈ N) (s : ∀ u : U, ∃ v : V, u * v.1⁻¹ ∈ N) {E : V → ℤ_[p]} (m : E ∈ HomClassModule p) (z : ∀ d, d.1 ∈ N → E d = 0) :
    ∃ E' ∈ HomClassModule (P := U) p, (∀ d, d.1 ∈ N → E' d = 0) ∧ E' ∘ Subgroup.inclusion h = E := by
  choose v hv using s
  obtain ⟨m1, m2⟩ := mem_hm_iff_continuous_additive.1 m
  have k (u : U) (w : V) (i : u * w.1⁻¹ ∈ N) : E (v u) = E w := by
    rw [← inv_mul_cancel_right (v u) w, m2, z, zero_add]
    simpa [mul_assoc] using mul_mem (inv_mem (hv u)) i
  let e : U →* Multiplicative ℤ_[p] := .mk' (fun u => ofAdd (E (v u))) fun a b => (k _ (v a * v b) (by
    simpa [mul_assoc] using mul_mem (n _ (hv b) _ a.2) (hv a))).trans (m2 _ _)
  have r (w : V) : E (v (Subgroup.inclusion h w)) = E w := k _ _ (by simp)
  refine ⟨fun u => E (v u), mem_hm_iff_continuous_additive.2 ⟨continuous_of_continuousAt_one e ?_, map_mul e⟩, fun d i => z _ (by simpa using mul_mem (inv_mem (hv d)) i), funext r⟩
  rw [← map_one (Subgroup.inclusion h)]
  exact (Topology.IsOpenEmbedding.inclusion h (o.preimage continuous_subtype_val)).continuousAt_iff.1 (m1.congr fun w => (r w).symm).continuousAt
theorem onto_of_characters_mod_p_trivial {O N I : Subgroup X.P} (o : IsClosed (O : Set X.P)) (i : IsClosed (I : Set X.P)) (l : I ≤ O) (q : T1.G.IsFreeQuotient p N O)
    (h : ∀ f : O →* Multiplicative (ZMod p), Continuous f → (∀ d : O, d.1 ∈ N ⊔ I → f d = 1) → ∀ d, f d = 1) : SetSubgroupPairCondition I N O := ⟨q.2.2.1, fun u m => by
  have e := coe_sup_eq_mul_of_conj_mem (S := I) fun d a s b => (q.2.2.2.1 d a).2 s (l b)
  obtain ⟨x, a, y, b, rfl⟩ := e.le (by_contra fun z : u ∉ N ⊔ I =>
    let ⟨f, a, b, d, k⟩ := exists_zmod_character_trivial_on_proper_closed o (e ▸ (q.1.isCompact.mul i.isCompact).isClosed) (q.2.1.trans le_sup_left) le_rfl m z; k (h f a b d))
  exact ⟨y, b, by simpa using a⟩⟩
theorem Pq_of_Ac {N θ} (h : X.ActsWithOrderPrimeToP N θ c) : HasOrderPrimeToP p c := ⟨h.2.1, fun U => by
  classical
  obtain ⟨A, a⟩ := H.exists_finset_stabilizer_subset_of_isOpen₂ X.T.lin X.T.inj U U.isOpen U.one_mem
  have f := A.finite_toSet.biUnion fun a _ => (H.isLocallyConstant_orbit_map₃ X.T.lin a).range_finite
  choose m m0 m1 using h.2.2.2
  have k (n : ℕ) : ∀ d, θ ^ n * X.T.af d = X.T.af ((c ^ n) d) * θ ^ n := n.rec (by simp) fun n b d => by rw [pow_succ, mul_assoc, h.2.2.1, ← mul_assoc, b, mul_assoc, pow_succ]; rfl
  refine ⟨∏ a ∈ f.toFinset, m a, fun o => (hp.out.prime.exists_mem_finset_dvd o).elim fun a b => m0 a b.2, fun y => a _ fun z b => ?_⟩
  have v (x) : (θ ^ ∏ a ∈ f.toFinset, m a) (X.T.af x z) = X.T.af x z := by
    obtain ⟨j, t⟩ := Finset.dvd_prod_of_mem m (f.mem_toFinset.2 (Set.mem_biUnion b ⟨x, rfl⟩))
    rw [t, pow_mul]; exact pow_mem (show θ ^ _ ∈ MulAction.stabilizer _ _ from m1 _) j
  rw [M.towerAction_mul_apply, ← v, ← RingAut.mul_apply, ← k, RingAut.mul_apply, ← M.towerAction_mul_apply, v, mul_inv_cancel, map_one, RingAut.one_apply]⟩
theorem framesStatement_of (tl : LayersOverTameLayer) (tg : InertiaProPTameLayersGood) (gg : GG) (ff : NormsInFreeQuotient) : FramesStatement := by
  intro p hp X ζ V z n K N₁ U N₀ h Λ₀ Λ θ c kk le fq kd la rs ti st
  have pq : HasOrderPrimeToP p c := let ⟨_, _, _, b⟩ := ti.1; Pq_of_Ac b
  let S : OpenSubgroup X.P := ⟨U, Subgroup.isOpen_mono h V.isOpen⟩
  have f0 := M.freeProPQuotient_of_subgroupOf ff (U := S) le fq
  have nm := fun d a => (f0.2.2.2.1 d a).2
  have on := onto_of_characters_mod_p_trivial S.isClosed V.isClosed h f0 fun f _ k d => by
    obtain ⟨x, y, e⟩ := T1.G.exists_eq_pow_zpow_mul_pow_zpow_of_not_dvd n 1 d
    rw [e, map_mul, map_zpow, map_zpow, k (d ^ V.toSubgroup.index) (Subgroup.mem_sup_right (V.toSubgroup.pow_index_mem d.1)), map_pow, pow_one, ← ofAdd_toAdd (f d), ← ofAdd_nsmul]
    simp
  obtain ⟨κ, f, hκ, hf, ta⟩ := exists_automorphisms_Ta_closure (c := c) (S := S) (O := V.toOpenSubgroup) ⟨pq, fun d m => ⟨(Ti_map_mem_iff_of_tame_le tg ti n h d).2 m, fun s o => by simpa [Subgroup.mem_bot.1 o] using m⟩,
    fun d m => ⟨(Ti_map_mem_iff_of_tame_le tg ti n le_rfl d).2 m, fun s _ => V.isNormal'.conj_mem d m s⟩, h, fun o => n (o.trans (Subgroup.relIndex_dvd_index_of_le h))⟩
  have : CompactSpace V.toSubgroup := isCompact_iff_compactSpace.1 V.isClosed.isCompact
  obtain ⟨a, b, sf⟩ := X.sq.2 V.toOpenSubgroup p hp.out
  have cj (s) : (∀ d ∈ N₀.subgroupOf V.toSubgroup, f s d ∈ N₀.subgroupOf V.toSubgroup) ∧ ∀ E ∈ Λ, E ∘ f s ∈ Λ :=
    ⟨fun d m => show (f s d).1 ∈ N₀ from hf s d ▸ nm _ m s s.2, fun E m => (la.2 E m).1 s _ fun d d' e => congrArg E (Subtype.ext ((hf s d).trans e.symm))⟩
  have ek (E) (m : E ∈ Λ) (d) : E (κ d) = E d := (la.2 E m).2.1 θ c ti d _ (hκ d)
  obtain ⟨N, n1, n2, n3, n4⟩ := gg p _ _ a b X.odd sf _ ta (N₀.subgroupOf V.toSubgroup) (HomClassModule p ⊓ ⨅ d ∈ N₀.subgroupOf V.toSubgroup, LinearMap.ker (LinearMap.proj d)) Λ
    (((ff p X.P S N₀ le fq).2 V.toOpenSubgroup).1 (le_antisymm (sup_le h le) fun u m => let ⟨d, a, b⟩ := on.2 u m; by simpa using mul_mem (Subgroup.mem_sup_right b) (Subgroup.mem_sup_left a)))
    (fun E => by simp [Submodule.mem_iInf]) (fun E m => by
      obtain ⟨E', a, b, rfl⟩ := exists_homClass_extension_over_complement h V.isOpen nm (fun u => let ⟨d, a, b⟩ := on.2 u u.2; ⟨⟨d, a⟩, b⟩) m.1 fun d i => by simpa using (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 m.2 d) i
      exact rs E' ((kd E').2 ⟨a, b⟩)) la.1 fun e m => by
    induction m using Subgroup.closure_induction'' with
    | mem e m =>
      obtain ⟨s, rfl⟩ | rfl := m
      exacts [cj s, ⟨fun d m => show (e d).1 ∈ N₀ from hκ d ▸ st _ m, fun E m => (funext (ek E m) : E ∘ e = E).symm ▸ m⟩]
    | inv_mem e m =>
      obtain ⟨s, rfl⟩ | rfl := m
      exacts [map_inv f s ▸ cj s⁻¹, ⟨fun d m => Pq_mem_of_map_mem_closed pq f0.1 st (show c (e⁻¹ d).1 ∈ N₀ by rw [← hκ]; simpa using Subgroup.mem_subgroupOf.1 m), fun E m => (funext fun d => by simpa using ek E m (e⁻¹ d) : E = E ∘ (e⁻¹ :)) ▸ m⟩]
    | one => exact ⟨fun _ => id, fun _ => id⟩
    | mul x y _ _ u v => exact ⟨fun d m => u.1 _ (v.1 d m), fun E m => v.2 _ (u.2 E m)⟩
  have e : (N.map V.toSubgroup.subtype).subgroupOf V.toSubgroup = N := Subgroup.comap_map_eq_self_of_injective V.toSubgroup.subtype_injective N
  have f1 := M.freeProPQuotient_of_subgroupOf ff (U := V.toOpenSubgroup) (Subgroup.map_subtype_le N) (e.symm ▸ n2)
  obtain ⟨I, i1, i2⟩ : ∃ I : Subgroup X.P, I = X.TowerInertiaSet X.v ∧ IsClosed (I : Set X.P) := ⟨H.valueInertiaSubgroup X (Gs_v_x X).1 (H.hasValueOfConstant_tower X (Gs_v_x X)), rfl, H.isClosed_inertia₂ X _⟩
  refine ⟨N.map V.toSubgroup.subtype, ?_, ⟨?_⟩, ?_, e.symm ▸ n2, e.symm ▸ n3, ?_⟩
  · rintro _ ⟨d, m, rfl⟩
    exact ⟨n1 m, d.2⟩
  · rintro x ⟨d, m, o⟩ s
    exact ⟨_, n4 _ (Subgroup.subset_closure (.inl ⟨s, rfl⟩)) d m, (hf s d).trans (congrArg (s.1 * · * s.1⁻¹) o)⟩
  · rintro _ ⟨d, m, rfl⟩
    exact ⟨_, n4 _ (Subgroup.subset_closure (.inr rfl)) d m, hκ d⟩
  rw [← i1]
  refine onto_of_characters_mod_p_trivial (I := I ⊓ K) V.isClosed (i2.inter kk.2.1) (fun d m => (tl p X ζ V z n).1 (i1.le m.1)) f1 fun g o k d => ?_
  obtain ⟨t, t1, t2⟩ := f1.2.2.2.2.2 _ le_rfl g V.isOpen f1.2.2.1 o fun d m => k d (Subgroup.mem_sup_left m)
  have q (d) : (p : ℤ_[p]) ∣ (t d).toAdd ↔ g d = 1 := by rw [← toAdd_eq_zero, ← t2, ← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  exact (q d).1 ((la.2 _ ((n3 fun d => (t d).toAdd).2 ⟨mem_hm_iff_continuous_additive.2 ⟨t1.2.1, map_mul t⟩, fun d m => t1.2.2 d ⟨d, m, rfl⟩⟩)).2.2 (.inl fun d a b => (q d).2 (k d (Subgroup.mem_sup_right ⟨i1.ge a, b⟩))) d)
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
