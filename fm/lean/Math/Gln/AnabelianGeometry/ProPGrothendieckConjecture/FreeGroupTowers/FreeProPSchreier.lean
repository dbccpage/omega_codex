import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.Statements

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions
section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem proP_of_isOpen_subgroup₄ [CompactSpace G] (h : ProP p G) {V : Subgroup G} (hV : IsOpen (V : Set G)) : ProP p V := by
  intro N hN _
  have ho : IsOpen (N.map V.subtype : Set G) := hV.isOpenMap_subtype_val _ hN
  have : Finite (G ⧸ N.map V.subtype) := Subgroup.quotient_finite_of_isOpen _ ho
  have : (N.map V.subtype).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hc : IsOpen ((N.map V.subtype).normalCore : Set G) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ ho))
  obtain ⟨n, hn⟩ := h _ hc inferInstance
  have h1 : N.index ∣ p ^ n := by
    rw [← hn]
    refine dvd_trans ?_ (Subgroup.index_dvd_of_le (Subgroup.normalCore_le _))
    rw [Subgroup.index_map_subtype]
    exact Dvd.intro _ rfl
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Fact.out).1 h1
  exact ⟨m, hm⟩

theorem isLocallyConstant_padicInt_toZModPow (a : ℕ) : IsLocallyConstant (PadicInt.toZModPow (p := p) a) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have h0 : (0 : ℝ) < (p : ℝ) ^ (-a : ℤ) := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  filter_upwards [Metric.closedBall_mem_nhds x h0] with y hy
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  exact mem_closedBall_iff_norm.1 hy

theorem character_eq_one_of_isOfFinOrder {h : ℕ} {x : Fin h → (⊤ : Subgroup G)} (hx : FreeSys p ⊤ h x) {a : ℕ} (χ : G →* Multiplicative (ZMod (p ^ a)))
    (hχ : IsLocallyConstant χ) {d : G} (hd : IsOfFinOrder d) : χ d = 1 := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨l, hl, hlx⟩ := OpenSubgroupsFreeSurfaceProP.PowerAutomorphism.exists_continuous_padic_hom_of_freeSystem p x hx fun i => ((χ (x i)).toAdd.val : ℤ_[p])
  have hP : IsPGroup p (Multiplicative (ZMod (p ^ a))) := IsPGroup.of_card (n := a) (by simp)
  have e := DualityKoszulLatticeNorm.locallyConstant_hom_unique_of_freeSystem p hx hP χ (fun g => Multiplicative.ofAdd (PadicInt.toZModPow a (l g).toAdd)) χ.map_mul
    (fun g g' => by simp) hχ (by
      have : IsLocallyConstant fun g => PadicInt.toZModPow a (l g).toAdd :=
        (isLocallyConstant_padicInt_toZModPow a).comp_continuous (continuous_toAdd.comp hl)
      exact this.comp Multiplicative.ofAdd) (fun i => by simp [hlx])
  have h1 : l d = 1 := by
    obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hd
    have := congrArg (fun g => (l g).toAdd) e
    simp only [map_pow, toAdd_pow, map_one, toAdd_one, smul_eq_zero, hn.ne', false_or] at this
    exact this
  rw [congrFun e d, h1]
  simp

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {r : ℕ}

theorem two_le_rank_and_exists_freeSys_of_isOpen (h : Fr p G r) {V : Subgroup G} (hV : IsOpen (V : Set G)) : 2 ≤ rk V r ∧ ∃ a, FreeSys p V (rk V r) a := by
  obtain ⟨-, hP, hr, e, he⟩ := h
  obtain ⟨n, a, ha, hn⟩ := CuspedSurfaceGroupWeights.RankFormulas.schreier_exists_freeSys_rank p hP e he V hV
  have : Finite (G ⧸ V) := Subgroup.quotient_finite_of_isOpen _ hV
  have h0 : 0 < V.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  obtain rfl : n = rk V (s + 2) := by
    show n = V.index * (s + 1) + 1
    rw [show s + 2 = (s + 1) + 1 from rfl, Nat.mul_succ] at hn
    omega
  exact ⟨Nat.succ_le_succ (Nat.mul_pos h0 (Nat.succ_pos s)), a, ha⟩

theorem isFreeProPOfRank_of_isOpen (h : Fr p G r) {V : Subgroup G} (hV : IsOpen (V : Set G)) : Fr p V (rk V r) :=
  let ⟨h2, _, ha⟩ := two_le_rank_and_exists_freeSys_of_isOpen h hV
  ⟨h.1, proP_of_isOpen_subgroup₄ h.2.1 hV, h2, _, OpenSubgroupModule.Rel.freeSys_top ha⟩

theorem torsion_eq_one_of_isFreeProPOfRank_of_isOfFinOrder (h : Fr p G r) {d : G} (hd : IsOfFinOrder d) : d = 1 := by
  by_contra h1
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := G) (U := {d}ᶜ) isOpen_compl_singleton
    (fun e => h1 (Set.mem_singleton_iff.1 e).symm)
  have hdN : d ∉ N.toSubgroup := fun e => hN e rfl
  have : N.toSubgroup.Normal := N.isNormal'
  let V : Subgroup G := Subgroup.zpowers d ⊔ N.toSubgroup
  have hV : IsOpen (V : Set G) := Subgroup.isOpen_mono le_sup_right N.isOpen
  obtain ⟨-, -, -, x, hx⟩ := isFreeProPOfRank_of_isOpen h hV
  let q := QuotientGroup.mk' N.toSubgroup
  have hq : ∀ v : V, q v ∈ Subgroup.zpowers (q d) := fun v => by
    have : V ≤ (Subgroup.zpowers (q d)).comap q := sup_le (Subgroup.zpowers_le.2 (Subgroup.mem_zpowers _)) fun g hg => by
      rw [Subgroup.mem_comap, show q g = 1 from (QuotientGroup.eq_one_iff g).2 hg]
      exact one_mem _
    exact this v.2
  let t : V →* Subgroup.zpowers (q d) := (q.comp V.subtype).codRestrict _ hq
  obtain ⟨n, hn⟩ := h.2.1 N.toSubgroup N.isOpen this
  have : Finite (G ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 ((IsPGroup.of_card (G := G ⧸ N.toSubgroup) hn).to_subgroup (Subgroup.zpowers (q d)))
  have ε : Multiplicative (ZMod (p ^ a)) ≃* Subgroup.zpowers (q d) := ha ▸ zmodCyclicMulEquiv inferInstance
  have : DiscreteTopology (G ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
  have ht : IsLocallyConstant t := (IsLocallyConstant.iff_continuous _).2
    ((QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _)
  have hdV : d ∈ V := Subgroup.mem_sup_left (Subgroup.mem_zpowers d)
  have := character_eq_one_of_isOfFinOrder hx (ε.symm.toMonoidHom.comp t) (ht.comp ε.symm) (d := ⟨d, hdV⟩)
    ((V.subtype_injective.isOfFinOrder_iff (f := V.subtype)).1 hd)
  have h2 : t ⟨d, hdV⟩ = 1 := ε.symm.map_eq_one_iff.1 this
  exact hdN ((QuotientGroup.eq_one_iff d).1 (congrArg Subtype.val h2))

theorem topologicalClosure_closure_freeSys_eq_top (hP : ProP p G) {x : Fin r → (⊤ : Subgroup G)} (hx : FreeSys p ⊤ r x) :
    (Subgroup.closure (Set.range fun i => (x i : G))).topologicalClosure = ⊤ :=
  OpenSubgroupsFreeSurfaceProP.CrossedMapSemisimplicity.eq_top_of_isClosed_of_freeSystem_mem p hP hx _ (Subgroup.isClosed_topologicalClosure _) fun i =>
    Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨i, rfl⟩)
end

example : (∀ (p r : ℕ) (G : Type) [Fact p.Prime] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (e : Fin r → (⊤ : Subgroup G)), FreeSys p ⊤ r e → ProP p G → 1 < r → p ≠ 2 →
      (∀ V : OpenSubgroup G, Fr p V.toSubgroup (V.toSubgroup.index * (r - 1) + 1)) ∧
      (∀ (d : G) (n : ℕ), 0 < n → d ^ n = 1 → d = 1) ∧
      ∃ s : Finset G, Dense (Subgroup.closure (s : Set G) : Set G)) ↔ allFreeProPSchreier := by
  have key : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G),
      Dense (H : Set G) ↔ H.topologicalClosure = ⊤ := fun G _ _ _ H => by
    rw [dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe, Subgroup.coe_eq_univ]
  constructor
  · rintro H p _ G _ _ _ _ _ _ r ⟨h1, h2, h3, e, he⟩
    obtain ⟨a, b, s, c⟩ := H p r G e he h2 h3 h1
    exact ⟨fun d hd => let ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hd; b d n hn e, ⟨s, (key _ _).1 c⟩, fun V hV => a ⟨V, hV⟩⟩
  · intro H p r G _ _ _ _ _ _ _ e he h2 h3 h1
    obtain ⟨b, ⟨s, c⟩, a⟩ := H p G r ⟨h1, h2, h3, e, he⟩
    exact ⟨fun V => a _ V.isOpen, fun d n hn e => b d (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, e⟩), s, (key _ _).2 c⟩

theorem allFreeProPSchreier_holds : allFreeProPSchreier := by
  classical
  intro p _ G _ _ _ _ _ _ r h
  refine ⟨fun d => torsion_eq_one_of_isFreeProPOfRank_of_isOfFinOrder h, ?_, fun V => isFreeProPOfRank_of_isOpen h⟩
  obtain ⟨-, hP, -, x, hx⟩ := h
  refine ⟨Finset.univ.image fun i => (x i : G), ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact topologicalClosure_closure_freeSys_eq_top hP hx
end ProPGrothendieck.FreeGroupTowers
