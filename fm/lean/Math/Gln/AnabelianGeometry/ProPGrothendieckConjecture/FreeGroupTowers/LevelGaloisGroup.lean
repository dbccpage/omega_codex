import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Main

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField

theorem inertia_eq_one_of_torsionFree {k Q KK : Type} [Field k] [Field KK] [Algebra k KK] [Group Q] (af : Q →* RingAut KK) [CharZero k]
    (hc : ∀ d c, af d (algebraMap k KK c) = algebraMap k KK c)
    (K1 : IntermediateField k KK) (h : ∀ d, ∀ z ∈ K1, af d z ∈ K1) [FiniteDimensional K1 KK]
    (htf : ∀ d : Q, IsOfFinOrder d → d = 1) (hr : ∀ (O : Place k KK) (d : Q), ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O → d = 1)
    (O1 : Place k K1) (d : Q) (hm : ProfiniteSurfaceGroupLocal.MapsPlaceTo (gal_res af K1 h) d O1 O1) : d = 1 := by
  have : CharZero K1 := algebraRat.charZero _
  obtain ⟨a1, -, a3⟩ := galois_exists_place_below_and_finite_places_above (k := k) (K := K1) (L := KK)
  obtain ⟨O, hO⟩ := a1 O1
  have hO' : ∀ z : K1, z ∈ O1.1 ↔ (z : KK) ∈ O.1 := fun z => by rw [← hO]; rfl
  have hn : ∀ (n : ℕ) (z : K1), z ∈ O1.1 ↔ gal_res af K1 h (d ^ n) z ∈ O1.1 := fun n => by
    induction n with
    | zero => intro z; rw [pow_zero, map_one]; rfl
    | succ n ih => intro z; rw [pow_succ', gal_mul, ← hm, ih]
  let P : ℕ → Place k KK := fun n => ⟨O.1.comap (af (d ^ n) : KK →+* KK), fun c => by
      change af (d ^ n) _ ∈ O.1
      rw [hc]; exact O.2.1 c, fun e => O.2.2 (top_le_iff.1 fun z _ => by
      have : af (d ^ n)⁻¹ z ∈ O.1.comap (af (d ^ n) : KK →+* KK) := by rw [e]; trivial
      change af (d ^ n) _ ∈ O.1 at this
      rwa [gal_inv'] at this)⟩
  have hP : ∀ n, P n ∈ {O : Place k KK | O.1.comap (algebraMap K1 KK) = O1.1} := fun n =>
    SetLike.ext fun z => by rw [hn n, hO']; rfl
  obtain ⟨n, m, hnm, e⟩ := (a3 O1).exists_lt_map_eq_of_forall_mem hP
  have he := hr O (d ^ m * (d ^ n)⁻¹) fun z => by
    have : af (d ^ n)⁻¹ z ∈ (P n).1 ↔ af (d ^ n)⁻¹ z ∈ (P m).1 := by rw [e]
    change af (d ^ n) _ ∈ O.1 ↔ af (d ^ m) _ ∈ O.1 at this
    rwa [gal_inv', ← gal_mul] at this
  refine htf d ?_
  by_contra hf
  exact hnm.ne' (injective_pow_iff_not_isOfFinOrder.2 hf (mul_inv_eq_one.1 he))

variable {k G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

omit [CharZero k] [IsAlgClosed k] [T2Space G] [TotallyDisconnectedSpace G] in
theorem exists_transcendental_mem_fixedField {K : Type} [Field K] [Algebra k K] {af : G →* RingAut K} (h : ProfiniteSurfaceGroupLocal.Lin k af) {y : K} (hy : Transcendental k y) :
    ∃ x ∈ fx k af ⊤, Transcendental k x := by
  by_contra! hx
  have : Algebra.IsIntegral k (fx k af ⊤) := ⟨fun x => by
    have := (not_not.1 (hx x x.2)).isIntegral
    exact (isIntegral_algHom_iff (fx k af ⊤).val (fx k af ⊤).val.injective).1 this⟩
  exact hy (isIntegral_trans y (isIntegral_fixedField_of_linear_action k G K af h y)).isAlgebraic

theorem galois_cofinal_fixingGroup_le_level (htf : ∀ d : G, IsOfFinOrder d → d = 1) {T : BranchedGaloisCover k G} {b Y} (h : Fam T b Y) (N : OpenNormalSubgroup G) :
    ∃ V ≤ N, (∀ d, (∀ z ∈ Y V, T.af d z = z) → d ∈ V) ∧ ∃ n, b V.toSubgroup n ∧ IsFunctionFieldOfGenus k (Y V) n := by
  obtain ⟨hY, -, V0, hF⟩ := h
  have : Nonempty (OpenNormalSubgroup G) := ⟨V0⟩
  have hk : ∀ d, (∀ V, ∀ z ∈ Y V, T.af d z = z) → d = 1 := fun d hd => by
    have : Finite (G ⧸ V0.toSubgroup) := V0.toSubgroup.quotient_finite_of_isOpen V0.isOpen
    have hi : V0.toSubgroup.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    refine htf d (isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.pos_of_ne_zero hi, ?_⟩)
    by_contra hne
    obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isOpen_compl_singleton (x := d ^ V0.toSubgroup.index)) (fun e => hne (Set.mem_singleton_iff.1 e).symm)
    obtain ⟨V, hV, h1, -⟩ := hF W
    refine hW (hV (h1 _ (V0.toSubgroup.pow_index_mem d) fun z hz => ?_)) rfl
    generalize V0.toSubgroup.index = n
    induction n with
    | zero => rw [pow_zero, map_one]; rfl
    | succ n ih => rw [pow_succ', gal_mul, ih, hd V z hz]
  let C : OpenNormalSubgroup G → Set G := fun V => ⋂ z ∈ Y V, {d | T.af d z = z}
  have hC : ∀ V d, d ∈ C V ↔ ∀ z ∈ Y V, T.af d z = z := fun V d => by simp [C]
  obtain ⟨W, hW⟩ : ∃ W, (V0 : Set G)ᶜ ∩ C W = ∅ := by
    refine CompatibilityTheory.IsCompact.elim_directed_family_closed (V0.isOpen.isClosed_compl.isCompact) C
      (fun V => isClosed_biInter fun z _ => ((isLocallyConstant_orbit_map₂ T.lin.2 z).isClopen_fiber z).isClosed) ?_ fun V W => ⟨V ⊓ W, ?_, ?_⟩
    · refine Set.disjoint_iff_inter_eq_empty.1 (Set.disjoint_left.2 fun d hd h2 => hd ?_)
      rw [hk d fun V => (hC V d).1 (Set.mem_iInter.1 h2 V)]
      exact one_mem V0
    · exact fun d hd => (hC _ d).2 fun z hz => (hC _ d).1 hd z (hY inf_le_left hz)
    · exact fun d hd => (hC _ d).2 fun z hz => (hC _ d).1 hd z (hY inf_le_right hz)
  obtain ⟨V, hV, h1, h2⟩ := hF (N ⊓ W)
  refine ⟨V, hV.trans inf_le_left, fun d hd => h1 d ?_ hd, h2⟩
  by_contra h0
  exact Set.disjoint_left.1 (Set.disjoint_iff_inter_eq_empty.2 hW) h0 ((hC _ d).2 fun z hz => hd z (hY (hV.trans inf_le_right) hz))

theorem galois_exists_tower_of_family (htf : ∀ d : G, IsOfFinOrder d → d = 1) (T : BranchedGaloisCover k G) (b Y) (h : Fam T b Y) :
    ∃ (T1 : BranchedGaloisCover k G) (θ : T1.KK →ₐ[k] T.KK), T1.Mor T θ ∧ (Unr T → Unr T1) ∧ HoldsForCofinalOpenNormal fun V => ∃ n, b V n ∧ IsFunctionFieldOfGenus k (fx k T1.af V) n := by
  have hGN := gn_holds₂ k
  have hGA := ga_holds₂ k G
  have hc := galois_cofinal_fixingGroup_le_level htf h
  obtain ⟨hY, hF, V0, -⟩ := h
  have : Nonempty (OpenNormalSubgroup G) := ⟨V0⟩
  have hdir : Directed (· ≤ ·) Y := fun V W => ⟨V ⊓ W, hY inf_le_left, hY inf_le_right⟩
  set K1 := ⨆ V, Y V with hK
  have hm : ∀ z, z ∈ K1 ↔ ∃ V, z ∈ Y V := fun z => by
    rw [← SetLike.mem_coe, hK, coe_iSup_of_directed hdir]; simp
  have hYK : ∀ V, Y V ≤ K1 := fun V => le_iSup Y V
  have hst : ∀ d, ∀ z ∈ K1, T.af d z ∈ K1 := fun d z hz => by
    obtain ⟨V, hV⟩ := (hm z).1 hz
    exact hYK V (hF V d z hV).1
  have hYf : ∀ V, Y V ≤ fx k T.af V.toSubgroup := fun V z hz =>
    (gal_mem T.af T.lin.1 _ z).2 fun d hd => (hF V d z hz).2 hd
  have hl : ProfiniteSurfaceGroupLocal.Lin k (gal_res T.af K1 hst) := ⟨fun d c => Subtype.ext (T.lin.1 d c),
    fun z => by simpa only [Subtype.ext_iff, gal_res_coe] using T.lin.2 z⟩
  have hm1 : ∀ V (z : K1), z ∈ fx k (gal_res T.af K1 hst) V ↔ (z : T.KK) ∈ fx k T.af V := fun V z => by
    rw [gal_mem _ hl.1, gal_mem _ T.lin.1]
    simp only [Subtype.ext_iff, gal_res_coe]
  obtain ⟨n0, hn0⟩ := T.curveCondition
  obtain ⟨y, hy0, hy⟩ : ∃ y : K1, y ∈ fx k (gal_res T.af K1 hst) ⊤ ∧ Transcendental k (y : T.KK) := by
    obtain ⟨V, -, -, n, -, hn⟩ := hc V0
    obtain ⟨x, hx0, hx⟩ := gal_tr hn
    have e := fun y : K1 => transcendental_algebraMap_iff (R := k) (S := K1) (A := T.KK) (a := y) (algebraMap K1 T.KK).injective
    obtain ⟨y, h1, h2⟩ := exists_transcendental_mem_fixedField hl ((e ⟨x, hYK V hx0⟩).1 hx)
    exact ⟨y, h1, (e y).2 h2⟩
  have htop : K1 ⊔ fx k T.af ⊤ = ⊤ := top_le_iff.1 fun z _ => by
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (T.lin.2 z)
      (show T.af 1 z = z by rw [map_one]; rfl)
    obtain ⟨V, hV, h1, -⟩ := hc N
    have e := gal_lvl hGA T V.toSubgroup V.isOpen (Y V ⊔ fx k T.af ⊤) le_sup_right
      (sup_le (hYf V) (adjoin.mono _ _ _ fun w hw d _ => hw d trivial))
      fun d hd => h1 d fun w hw => hd w ((le_sup_left : Y V ≤ _) hw)
    have hz : z ∈ fx k T.af V.toSubgroup := (gal_mem _ T.lin.1 _ _).2 fun d hd => hN (hV hd)
    rw [← e] at hz
    exact sup_le_sup_right (hYK V) _ hz
  have := gal_fin hn0 hy ((hm1 ⊤ y).1 hy0) y.2 htop
  have hcrv : ∃ n, IsFunctionFieldOfGenus k (fx k (gal_res T.af K1 hst) ⊤) n := by
    let j : fx k (gal_res T.af K1 hst) ⊤ →ₐ[k] fx k T.af ⊤ :=
      (K1.val.comp (fx k (gal_res T.af K1 hst) ⊤).val).codRestrict (fx k T.af ⊤).toSubalgebra
        fun z => (hm1 ⊤ z).1 z.2
    obtain ⟨m, -, hm', -⟩ := (hGN _ _ _ hn0).2 j fun e => by
      have : j ⟨y, hy0⟩ ∈ j.fieldRange := ⟨_, rfl⟩
      rw [e, mem_bot] at this
      obtain ⟨c, hc⟩ := this
      have hc' : algebraMap k T.KK c = y := congrArg Subtype.val hc
      exact hy (hc' ▸ isAlgebraic_algebraMap c)
    exact ⟨m, hm'⟩
  let T1 : BranchedGaloisCover k G :=
    { KK := K1
      af := gal_res T.af K1 hst
      lin := hl
      inj := (injective_iff_map_eq_one _).2 fun d hd => by
        by_contra hne
        obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
          (isOpen_compl_singleton (x := d)) (fun e => hne (Set.mem_singleton_iff.1 e).symm)
        obtain ⟨V, hV, h1, -⟩ := hc N
        refine hN (hV (h1 d fun z hz => ?_)) rfl
        have := gal_res_coe T.af K1 hst d ⟨z, hYK V hz⟩
        rw [hd] at this
        exact this.symm
      curveCondition := hcrv
      ram := gal_ram T.af T.lin.1 K1 hst htf T.ram }
  refine ⟨T1, K1.val, fun d z => rfl, fun hu => inertia_eq_one_of_torsionFree T.af T.lin.1 K1 hst htf hu, fun N0 hN0 => ?_⟩
  obtain ⟨m, hm'⟩ := hcrv
  obtain ⟨s, hs⟩ := gal_fg hm'
  choose W hW using fun z : K1 => (hm z).1 z.2
  obtain ⟨N, hN⟩ : ∃ N : OpenNormalSubgroup G, ∀ z ∈ s, (z : T.KK) ∈ Y N := by
    classical
    clear hs
    induction s using Finset.induction_on with
    | empty => exact ⟨V0, by simp⟩
    | insert x s _ ih =>
      obtain ⟨N, hN⟩ := ih
      refine ⟨N ⊓ W x, fun z hz => ?_⟩
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact hY inf_le_right (hW _)
      · exact hY inf_le_left (hN z hz)
  obtain ⟨N1, hN1⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hN0 N0.one_mem
  obtain ⟨V, hV, h1, n, hn, hG⟩ := hc (N ⊓ N1)
  have e : (Y V).comap K1.val = fx k (gal_res T.af K1 hst) V.toSubgroup :=
    gal_lvl hGA T1 V.toSubgroup V.isOpen ((Y V).comap K1.val)
      (hs.ge.trans (adjoin_le_iff.2 fun z hz => hY (hV.trans inf_le_left) (hN z hz)))
      (fun z hz => (hm1 _ z).2 (hYf V hz))
      fun d hd => h1 d fun z hz => congrArg Subtype.val (hd ⟨z, hYK V hz⟩ hz)
  refine ⟨V.toSubgroup, fun d hd => hN1 ((hV.trans inf_le_right) hd), V.isOpen, V.isNormal', n, hn, ?_⟩
  change IsFunctionFieldOfGenus k (fx k (gal_res T.af K1 hst) V.toSubgroup) n
  rw [← e]
  let φ : Y V ≃+* (Y V).comap K1.val :=
    { toFun := fun z => ⟨⟨z, hYK V z.2⟩, z.2⟩
      invFun := fun z => ⟨z.1.1, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact ((hGN _ _ _ hG).1 (RingEquiv.refl k) φ (fun _ => rfl) n).2 rfl

theorem allFreeGaloisSubtowerOfLevelFamily_of_schreier (hS : allFreeProPSchreier) : allFreeGaloisSubtowerOfLevelFamily := fun p _ _ _ _ _ G _ _ _ _ _ _ r hF =>
  galois_exists_tower_of_family (hS p G r hF).1

example (p : ℕ) [Fact p.Prime] (r : ℕ) : (∀ (T : BranchedGaloisCover k G) (Y : OpenNormalSubgroup G → IntermediateField k T.KK) (V0 : OpenNormalSubgroup G)
    (b : Subgroup G → ℕ → Prop), Fr p G r → (∀ V W, V ≤ W → ∀ z ∈ Y W, z ∈ Y V) → (∀ V, ∀ z ∈ Y V, ∀ d, T.af d z ∈ Y V) →
    (∀ V, ∀ z ∈ Y V, ∀ d ∈ V, T.af d z = z) →
    (∀ N, ∃ (V : OpenNormalSubgroup G) (n : ℕ), V ≤ N ∧ IsFunctionFieldOfGenus k (Y V) n ∧ b V.toSubgroup n ∧ ∀ d, d ∈ V0 → d ∉ V → ∃ z ∈ Y V, T.af d z ≠ z) →
    ∃ T1 : BranchedGaloisCover k G, (∃ θ : T1.KK →ₐ[k] T.KK, ∀ z d, T.af d (θ z) = θ (T1.af d z)) ∧
      (∀ (O1 : Place k T1.KK) d, d ≠ 1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo T1.af d O1 O1 → ∃ (O : Place k T.KK) (e : G), e ≠ 1 ∧ ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af e O O) ∧
      ∀ N : OpenSubgroup G, ∃ (V : OpenNormalSubgroup G) (n : ℕ), V.toSubgroup ≤ N.toSubgroup ∧ IsFunctionFieldOfGenus k (fx k T1.af V.toSubgroup) n ∧ b V.toSubgroup n) ↔
    FreeGaloisSubtowerOfLevelFamily p k G r := by
  constructor
  · rintro H hF T b Y ⟨h1, h2, V0, h3⟩
    obtain ⟨T1, ⟨θ, a1⟩, a2, a3⟩ := H T Y V0 b hF (fun V W e z hz => h1 e hz) (fun V z hz d => (h2 V d z hz).1)
      (fun V z hz d => (h2 V d z hz).2) fun N => by
        obtain ⟨V, c1, c2, n, c3, c4⟩ := h3 N
        exact ⟨V, n, c1, c4, c3, fun d hd hn => by by_contra! x; exact hn (c2 d hd x)⟩
    refine ⟨T1, θ, fun d z => (a1 z d).symm, fun u O d hm => by_contra fun hd => ?_, fun N hN => ?_⟩
    · obtain ⟨O', e, he, hm'⟩ := a2 O d hd hm
      exact he (u O' e hm')
    · obtain ⟨V, n, c1, c2, c3⟩ := a3 ⟨N, hN⟩
      exact ⟨_, c1, V.isOpen, V.isNormal', n, c3, c2⟩
  · intro H T Y V0 b hF h1 h2 h3 h4
    obtain ⟨T1, θ, a1, a2, a3⟩ := H hF T b Y ⟨fun V W e z hz => h1 V W e z hz, fun V d z hz => ⟨h2 V z hz d, h3 V z hz d⟩, V0, fun N => by
      obtain ⟨V, n, c1, c2, c3, c4⟩ := h4 N
      exact ⟨V, c1, fun d hd x => by_contra fun hn => let ⟨z, hz, e⟩ := c4 d hd hn; e (x z hz), n, c3, c2⟩⟩
    refine ⟨T1, ⟨θ, fun z d => (a1 d z).symm⟩, fun O d hd hm => by_contra fun x => hd (a2 (fun O' e he => by_contra fun h => x ⟨O', e, h, he⟩) O d hm), fun N => ?_⟩
    obtain ⟨V, c1, c2, c3, n, c4, c5⟩ := a3 N N.isOpen
    exact ⟨⟨⟨V, c2⟩, c3⟩, n, c1, c5, c4⟩
end ProPGrothendieck.FreeGroupTowers
