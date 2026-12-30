import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.UnramifiedMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
variable {p : ℕ} [Fact p.Prime]
theorem gr_char {H : Type} [Group H] [Finite H] (hH : IsPGroup p H) {K : Subgroup H} (hK : K ≠ ⊤) : ∃ φ : H →* Multiplicative (ZMod p), K ≤ φ.ker ∧ φ.ker ≠ ⊤ := by
  obtain ⟨M, hM, le⟩ := (eq_top_or_exists_le_coatom K).resolve_left hK
  have := hH.isNilpotent
  have : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
  have : Nontrivial (H ⧸ M) := QuotientGroup.nontrivial_iff.2 hM.1
  obtain ⟨n, hn, e⟩ := (hH.to_quotient M).nontrivial_iff_card.1 this
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := H ⧸ M) p (e ▸ dvd_pow_self p hn.ne')
  have y1 : y ≠ 1 := by
    rintro rfl
    rw [orderOf_one] at hy
    exact (Fact.out : p.Prime).ne_one hy.symm
  have top : (Subgroup.zpowers y).comap (QuotientGroup.mk' M) = ⊤ := by
    refine hM.2 _ (lt_of_le_of_ne (fun x hx => ?_) fun q => ?_)
    · rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 hx]
      exact one_mem _
    · obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M y
      have : x ∈ (Subgroup.zpowers (QuotientGroup.mk' M x)).comap (QuotientGroup.mk' M) := Subgroup.mem_zpowers _
      rw [← q] at this
      exact y1 ((QuotientGroup.eq_one_iff x).2 this)
  have top' : Subgroup.zpowers y = ⊤ := by
    rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M) (Subgroup.zpowers y), top]
    exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective M)
  have cd : Nat.card (H ⧸ M) = p := by rw [← Subgroup.card_top, ← top', Nat.card_zpowers, hy]
  let i := mulEquivOfPrimeCardEq (G' := Multiplicative (ZMod p)) cd (by simp)
  have k : (i.toMonoidHom.comp (QuotientGroup.mk' M)).ker = M := by
    ext x
    simp
  exact ⟨_, k.symm ▸ le, k.symm ▸ hM.1⟩
theorem gr_two {P : Type} [Group P] [Finite P] (hP : IsPGroup p P) {a b : P} {H : Subgroup P} (e : H = Subgroup.closure {a, b}) (ha : a ∈ H) (hb : b ∈ H)
    (h : a ∉ Subgroup.zpowers b) : ∃ φ : H →* Multiplicative (ZMod p), φ ⟨a, ha⟩ ≠ 1 ∧ φ ⟨b, hb⟩ = 1 := by
  obtain ⟨φ, le, ne⟩ := gr_char (hP.to_subgroup H) (K := (Subgroup.zpowers b).subgroupOf H) fun q => h (Subgroup.subgroupOf_eq_top.1 q ha)
  have b1 : φ ⟨b, hb⟩ = 1 := le (show (⟨b, hb⟩ : H) ∈ _ from Subgroup.mem_zpowers b)
  refine ⟨φ, fun a1 => ne (eq_top_iff.2 fun x _ => ?_), b1⟩
  have : H ≤ φ.ker.map H.subtype := by
    refine e.le.trans ((Subgroup.closure_le _).2 ?_)
    rintro y (rfl | rfl)
    exacts [⟨_, a1, rfl⟩, ⟨_, b1, rfl⟩]
  obtain ⟨y, hy, q⟩ := this x.2
  rwa [← Subtype.ext q]
theorem gr_lc : IsLocallyConstant (PadicInt.toZMod : ℤ_[p] → ZMod p) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
  exact mem_ball_iff_norm.1 hy
theorem gr_lift (Y : ClosedProPSurfaceGroup p) (O : OpenSubgroup Y.Q) (φ : O.toSubgroup →* Multiplicative (ZMod p)) (hφ : IsLocallyConstant φ) :
    ∃ n : Y.Q → ℤ_[p], NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 (zC p ∘ n) ∧ ∀ u : O.toSubgroup, PadicInt.toZMod (n u) = (φ u).toAdd := by
  classical
  obtain ⟨h, x, -, z, -, sf⟩ := (systemsCocyclesSecondHomology_holds p Y O.toSubgroup).1 O.isOpen
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  obtain ⟨D, ψ, c, -, hc, -, cx, k⟩ := cocyclesWithGivenValues_holds p h O.toSubgroup ℤ_[p] z 0 (fun i => ((φ (z i)).toAdd.val : ℤ_[p])) (exists_index_eq_prime_pow_of_isOpen Y _ O.isOpen) sf norm_one.le
    (by simpa using PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p]) |>.2 dvd_rfl) (by simp) (by simp [sy])
  have ad : ∀ a b, c (a * b) = c a + c b := fun a b => by
    have : ψ a = 1 := by simpa [sub_eq_zero] using (k a).1
    rw [((k a).2.2 b).2, this, one_mul]
  refine ⟨fun u => if hu : u ∈ O.toSubgroup then c ⟨u, hu⟩ else 0, zc_of_extends_cocycle 1 (zC p ∘ c) continuous_const (continuous_zC.comp hc) rfl (fun a b => by simp [ad]) _ _ fun a => ⟨rfl, ?_⟩, fun u => ?_⟩
  · simp only [Function.comp, dif_pos a.2]
  · simp only [dif_pos u.2]
    let φ' : O.toSubgroup →* Multiplicative (ZMod p) := MonoidHom.mk' (fun a => .ofAdd (PadicInt.toZMod (c a))) fun a b => by rw [ad, map_add, ofAdd_add]
    have l' : IsLocallyConstant φ' := (gr_lc.comp_continuous hc).comp Multiplicative.ofAdd
    have cl : IsClosed (φ'.eqLocus φ : Set O.toSubgroup) := ⟨l'.prodMk hφ {q | q.1 = q.2}ᶜ⟩
    have : Subgroup.closure (Set.range z) ≤ φ'.eqLocus φ := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      show Multiplicative.ofAdd (PadicInt.toZMod (c (z i))) = φ (z i)
      rw [show c (z i) = _ from congrFun cx i]
      simp
    have hu : u ∈ (φ'.eqLocus φ : Set O.toSubgroup) := cl.closure_subset_iff.2 this (D u)
    exact congrArg Multiplicative.toAdd hu
theorem gr_lev (Y : ClosedProPSurfaceGroup p) (N : OpenNormalSubgroup Y.Q) (a b : Y.Q) : ∃ O : OpenSubgroup Y.Q, a ∈ O ∧ b ∈ O ∧ ∀ u v : Y.Q, ({u, v} : Set _) = {a, b} →
    (u : Y.Q ⧸ N.toSubgroup) ∉ Subgroup.zpowers (v : Y.Q ⧸ N.toSubgroup) →
    ∃ n : Y.Q → ℤ_[p], NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 (zC p ∘ n) ∧ PadicInt.toZMod (n u) ≠ 0 ∧ PadicInt.toZMod (n v) = 0 := by
  let f := QuotientGroup.mk' N.toSubgroup
  let H := Subgroup.closure {f a, f b}
  have : Finite (Y.Q ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  have : DiscreteTopology (Y.Q ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
  have lf : IsLocallyConstant f := (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
  obtain ⟨e, he⟩ := Y.pro N.toOpenSubgroup
  let O : OpenSubgroup Y.Q := ⟨H.comap f, lf _⟩
  refine ⟨O, Subgroup.subset_closure (Or.inl rfl), Subgroup.subset_closure (Or.inr rfl), fun u v q h => ?_⟩
  have eH : H = Subgroup.closure {f u, f v} := by rw [← Set.image_pair, q, Set.image_pair]
  have hu : f u ∈ H := eH ▸ Subgroup.subset_closure (Or.inl rfl)
  have hv : f v ∈ H := eH ▸ Subgroup.subset_closure (Or.inr rfl)
  obtain ⟨φ, h1, h2⟩ := gr_two (IsPGroup.of_card he) eH hu hv h
  obtain ⟨n, z, k⟩ := gr_lift Y O (φ.comp (f.subgroupComap H))
    ((IsLocallyConstant.desc (f.subgroupComap H) Subtype.val (lf.comp_continuous continuous_subtype_val) Subtype.val_injective).comp φ)
  exact ⟨n, z, (k ⟨u, hu⟩).trans_ne h1, (k ⟨v, hv⟩).trans h2⟩
theorem gr_holds : ElementsSeenByOpenHoms := by
  intro p _ Y a b
  have inj : Function.Injective (zC p) := (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
  have sep : ∀ c : Y.Q, c ≠ 1 → ∃ N : OpenNormalSubgroup Y.Q, (c : Y.Q ⧸ N.toSubgroup) ≠ 1 := fun c hc => by
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := c)) hc.symm
    exact ⟨N, fun q => hN ((QuotientGroup.eq_one_iff c).1 q) rfl⟩
  refine ⟨fun ha => ?_, fun hab => ?_⟩
  · obtain ⟨N, hN⟩ := sep a ha
    obtain ⟨O, m, -, k⟩ := gr_lev Y N a 1
    obtain ⟨n, z, h, -⟩ := k a 1 rfl (by simpa using hN)
    refine ⟨O, _, m, z, fun q => h ?_⟩
    rw [inj (q.trans (map_zero _).symm), map_zero]
  · obtain ⟨N, hN⟩ := sep (a * b * (b * a)⁻¹) fun q => hab (mul_inv_eq_one.1 q)
    have nc : ¬ Commute (a : Y.Q ⧸ N.toSubgroup) b := fun q => hN (by rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_mul, QuotientGroup.mk_mul, q.eq, mul_inv_cancel])
    obtain ⟨O, ma, mb, k⟩ := gr_lev Y N a b
    obtain ⟨n, z, h1, h2⟩ := k a b rfl fun ⟨i, q⟩ => nc (q ▸ Commute.zpow_self _ i)
    obtain ⟨m, z', h3, h4⟩ := k b a (Set.pair_comm _ _) fun ⟨i, q⟩ => nc (q ▸ Commute.self_zpow _ i)
    refine ⟨O, _, _, ma, mb, z, z', fun q => ?_⟩
    have : n a * m b = n b * m a := inj (by rw [map_mul, map_mul]; exact q)
    have := congrArg PadicInt.toZMod this
    rw [map_mul, map_mul, h2, zero_mul] at this
    exact mul_ne_zero h1 h3 this
end ProPGrothendieck.HyperbolicCurves
