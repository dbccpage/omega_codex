import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Main

noncomputable section
namespace ProPGrothendieck.ProSigmaSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField

theorem eq_and_eq_zero_of_riemannHurwitz_closed {g n m d : ℕ} {r : ℤ} (hg : 2 ≤ g) (h1 : n ≤ m * (g - 1) + 1) (h2 : m ≤ d) (hr : 0 ≤ r)
    (h3 : 2 * (n : ℤ) - 2 = d * (2 * (g : ℤ) - 2) + r) : d = m ∧ r = 0 := by
  obtain ⟨g, rfl⟩ : ∃ g1, g = g1 + 1 := ⟨g - 1, by omega⟩
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h2
  rw [Nat.add_sub_cancel] at h1
  have h1' : (n : ℤ) ≤ m * g + 1 := by exact_mod_cast h1
  have h4 : (c : ℤ) ≤ c * g := by exact_mod_cast Nat.le_mul_of_pos_right c (by omega : 0 < g)
  push_cast at h3
  have h5 : (c : ℤ) * g * 2 + r ≤ 0 := by nlinarith
  omega

theorem galois_unramified_of_small_genus {k M B : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Field B] [Algebra k M] [Algebra k B]
    [Algebra M B] [IsScalarTower k M B] [FiniteDimensional M B] {g n m : ℕ} (hg : 2 ≤ g) (hM : IsFunctionFieldOfGenus k M g) (hB : IsFunctionFieldOfGenus k B n)
    (h1 : n ≤ m * (g - 1) + 1) (h2 : m ≤ Nat.card Gal(B/M)) : Nat.card Gal(B/M) = m ∧ IsGalois M B ∧
      ∀ (O : Place k B) (s : Gal(B/M)), (∀ z, z ∈ O.1 ↔ s z ∈ O.1) → s = 1 := by
  classical
  obtain ⟨_, _, _, rfl⟩ := hM
  obtain ⟨_, _, _, rfl⟩ := hB
  obtain ⟨hπ0, hF2⟩ := FunctionFieldAdelesRiemannRoch.fundamentalEquality_holds k M B
  choose π hπ using hπ0
  choose tb htb using fun b : Place k M => exists_isUnif_thm b
  let e : Place k B → ℤ := fun V' => FunctionFieldAdelesRiemannRoch.ord V' (algebraMap M B (tb (π V')))
  have he : ∀ (V' : Place k B) (V0 : Place k M) (s : M),
      V'.1.comap (algebraMap M B) = V0.1 → IsUnif V0 s → e V' = FunctionFieldAdelesRiemannRoch.ord V' (algebraMap M B s) := by
    intro V' V0 s hV0 hs
    have e0 : V0 = π V' := Subtype.ext (hV0.symm.trans (hπ V'))
    subst e0
    show FunctionFieldAdelesRiemannRoch.ord V' _ = _
    rw [FunctionFieldAdelesRiemannRoch.ord_algebraMap_eq_ramification_mul hV0 (htb _) s, FunctionFieldAdelesRiemannRoch.ord_unif _ hs, mul_one]
  obtain ⟨hfin, hrh⟩ := FunctionFieldAdelesRiemannRoch.riemannHurwitzFormula_holds₄ k M B e he
  have h3 : ∀ V' : Place k B, 0 ≤ e V' - 1 := fun V' => sub_nonneg.2 ((hF2 (π V') _ (htb _)).2.1 V' (hπ V'))
  have h4 : Nat.card Gal(B/M) ≤ Module.finrank M B := by
    rw [Nat.card_eq_fintype_card]; exact AlgEquiv.card_le
  obtain ⟨h5, h6⟩ := eq_and_eq_zero_of_riemannHurwitz_closed hg h1 (h2.trans h4) (finsum_nonneg h3) hrh
  have h7 : Nat.card Gal(B/M) = Module.finrank M B := by omega
  have hG : IsGalois M B := IsGalois.of_card_aut_eq_finrank M B h7
  have h8 : ∀ V', e V' = 1 := fun V' => by
    have := single_le_finsum V' hfin h3
    have := h3 V'
    omega
  refine ⟨by omega, hG, fun O s hs => ?_⟩
  let : TopologicalSpace (Gal(B/M)) := ⊥
  have : DiscreteTopology (Gal(B/M)) := ⟨rfl⟩
  let af : Gal(B/M) →* RingAut B := MulSemiringAction.toRingAut _ B
  have hl : ProfiniteSurfaceGroupLocal.Lin k af := ⟨fun f c => by
    rw [IsScalarTower.algebraMap_apply k M B]; exact f.commutes _, fun z => isOpen_discrete _⟩
  have hf : ProfiniteSurfaceGroupLocal.Fix af (IsScalarTower.toAlgHom k M B) := fun z =>
    (IsGalois.mem_range_algebraMap_iff_fixed z).symm
  obtain ⟨-, -, h9⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k M Gal(B/M) B af _ hl hf
  obtain ⟨a1, -, a3⟩ := hF2 (π O) _ (htb _)
  set A := {V' : Place k B | V'.1.comap (algebraMap M B) = (π O).1}
  have a4 : A.ncard = Module.finrank M B := by
    rw [finsum_mem_congr (s := A) (t := A) (g := fun _ => (1 : ℤ)) rfl (fun V' hV' => (he V' (π O) _ hV' (htb _)).symm.trans (h8 V')),
      finsum_mem_eq_finite_toFinset_sum _ a1] at a3
    rw [Set.ncard_eq_toFinset_card _ a1]
    simpa using a3
  have : ∀ P : A, ∃ f, ProfiniteSurfaceGroupLocal.MapsPlaceTo af f P.1 O := fun P => (h9 P.1 O).1 (P.2.trans (hπ O).symm)
  choose F hF using this
  have hi : ∀ (P : Place k B) f, ProfiniteSurfaceGroupLocal.MapsPlaceTo af f P O → ProfiniteSurfaceGroupLocal.MapsPlaceTo af f O O → P = O := fun P f a b =>
    Subtype.ext (SetLike.ext fun z => by rw [a z, b z])
  have hinj : Function.Injective F := fun P P' c =>
    Subtype.ext (Subtype.ext (SetLike.ext fun z => by rw [hF P z, hF P' z, c]))
  have hb := (Nat.bijective_iff_injective_and_card F).2 ⟨hinj, by rw [h7, ← a4]; rfl⟩
  obtain ⟨P, hP⟩ := hb.2 s
  obtain ⟨P', hP'⟩ := hb.2 1
  have b1 := hi P s (hP ▸ hF P) hs
  have b2 := hi P' 1 (hP' ▸ hF P') fun _ => Iff.rfl
  rw [← hP, ← hP', Subtype.ext (b1.trans b2.symm)]

variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q]

theorem surfaceFamily_level_fixed_and_stabilizer {KK : Type} [Field KK] [Algebra k KK] (af : Q →* RingAut KK) {M B : IntermediateField k KK} (hle : M ≤ B)
    (V : Subgroup Q) {g n : ℕ} (hg : 2 ≤ g) (hM : IsFunctionFieldOfGenus k M g) (hB : IsFunctionFieldOfGenus k B n) (h1 : n ≤ V.index * (g - 1) + 1)
    (hf : ∀ d, ∀ z ∈ M, af d z = z) (hs : ∀ d, ∀ z ∈ B, af d z ∈ B) (hV : ∀ d, (∀ z ∈ B, af d z = z) ↔ d ∈ V) :
    (∀ z ∈ B, (∀ d, af d z = z) → z ∈ M) ∧ ∀ (O : Place k B) d, ProfiniteSurfaceGroupLocal.MapsPlaceTo (gal_res af B hs) d O O → d ∈ V := by
  let _ : Algebra M B := (inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower k M B := .of_algebraMap_eq fun c => rfl
  obtain ⟨y, hy, hy'⟩ := gal_tr hM
  have : FiniteDimensional M B := (finiteDimensional_and_genus_of_subfield_ne_bot hB (⟨y, hy⟩ : M) fun h => by
    obtain ⟨c, hc⟩ := mem_bot.1 h
    have hc' : algebraMap k KK c = y := congrArg Subtype.val hc
    exact hy' (hc' ▸ isAlgebraic_algebraMap c)).1
  let φ : Q →* Gal(B/M) := MonoidHom.mk' (fun d => AlgEquiv.ofRingEquiv (f := gal_res af B hs d)
    fun x => Subtype.ext (hf d x x.2)) fun d e => AlgEquiv.ext fun z => Subtype.ext (gal_mul af d e z)
  have hk : φ.ker = V := by
    ext d
    rw [← hV, MonoidHom.mem_ker]
    exact ⟨fun h z hz => congrArg Subtype.val (AlgEquiv.ext_iff.1 h ⟨z, hz⟩),
      fun h => AlgEquiv.ext fun z => Subtype.ext (h z z.2)⟩
  have hi : V.index = Nat.card φ.range := by rw [← hk, Subgroup.index_ker]
  obtain ⟨a1, a2, a3⟩ := galois_unramified_of_small_genus hg hM hB h1 (hi ▸ Subgroup.card_le_card_group _)
  have hr : φ.range = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [a1, hi])
  refine ⟨fun z hz h => ?_, fun O d h => hk ▸ a3 O (φ d) h⟩
  obtain ⟨w, hw⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := M) (⟨z, hz⟩ : B)).2 fun s => by
    obtain ⟨d, rfl⟩ := MonoidHom.range_eq_top.1 hr s
    exact Subtype.ext (h d)
  have hw' : (w : KK) = z := congrArg Subtype.val hw
  exact hw' ▸ w.2

theorem galois_exists_family_punit (g : ℕ) (hg : 2 ≤ g) : ∃ (T : BranchedGaloisCover k PUnit) (Y : _), T.Fam g Y ∧ ∀ V, V.toSubgroup = ⊤ → IsFunctionFieldOfGenus k (Y V) g := by
  obtain ⟨T, hT, -⟩ := exists_full_tower_trivial_group k g
  have h1 : ∀ d z, T.af d z = z := fun d z => by rw [Subsingleton.elim d 1, map_one]; rfl
  refine ⟨T, fun _ => fx k T.af ⊤, ⟨antitone_const, fun V => ⟨fun d z hz => by rwa [h1],
    fun d => ⟨fun _ => V.one_mem, fun _ z _ => h1 d z⟩, g, ?_, hT.1⟩⟩, fun _ _ => hT.1⟩
  rw [Subsingleton.elim V.toSubgroup ⊤, Subgroup.index_top]
  omega

theorem allGaloisProSigmaSurfaceSolutionOfFamily_holds : allGaloisProSigmaSurfaceSolutionOfFamily := by
  intro k _ _ _ Q _ _ _ _ _ _ g hg T Y ⟨hY, hF⟩ h0
  let V0 : OpenNormalSubgroup Q := { toOpenSubgroup := ⊤, isNormal' := Subgroup.normal_top }
  have : Nonempty (OpenNormalSubgroup Q) := ⟨V0⟩
  have hdir : Directed (· ≤ ·) Y := fun V W => ⟨V ⊓ W, hY inf_le_left, hY inf_le_right⟩
  set K1 := ⨆ V, Y V with hK
  have hm : ∀ z, z ∈ K1 ↔ ∃ V, z ∈ Y V := fun z => by
    rw [← SetLike.mem_coe, hK, coe_iSup_of_directed hdir]; simp
  have hYK : ∀ V, Y V ≤ K1 := fun V => le_iSup Y V
  have hst : ∀ d, ∀ z ∈ K1, T.af d z ∈ K1 := fun d z hz => by
    obtain ⟨V, hV⟩ := (hm z).1 hz
    exact hYK V ((hF V).1 d z hV)
  have hc1 : ∀ d c, gal_res T.af K1 hst d (algebraMap k K1 c) = algebraMap k K1 c :=
    fun d c => Subtype.ext (T.lin.1 d c)
  have hf0 : ∀ d, ∀ z ∈ Y V0, T.af d z = z := fun d => ((hF V0).2.1 d).2 trivial
  have hL := fun V : OpenNormalSubgroup Q => surfaceFamily_level_fixed_and_stabilizer T.af (hY (show V ≤ V0 from fun _ _ => trivial)) V.toSubgroup hg
    (h0 V0 rfl) (hF V).2.2.choose_spec.2 (hF V).2.2.choose_spec.1 hf0 (hF V).1 (hF V).2.1
  have hone : ∀ d : Q, (∀ V : OpenNormalSubgroup Q, d ∈ V) → d = 1 := fun d h => by
    by_contra hne
    obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isOpen_compl_singleton (x := d)) (fun e => hne (Set.mem_singleton_iff.1 e).symm)
    exact hV (h V) rfl
  have e : (Y V0).comap K1.val = fx k (gal_res T.af K1 hst) ⊤ := SetLike.ext fun z => by
    rw [gal_mem _ hc1]
    refine ⟨fun hz d _ => Subtype.ext (hf0 d _ hz), fun h => ?_⟩
    obtain ⟨V, hV⟩ := (hm z).1 z.2
    exact (hL V).1 z hV fun d => congrArg Subtype.val (h d trivial)
  have hG : IsFunctionFieldOfGenus k (fx k (gal_res T.af K1 hst) ⊤) g := by
    rw [← e]
    let φ : Y V0 ≃+* (Y V0).comap K1.val :=
      { toFun := fun z => ⟨⟨z, hYK V0 z.2⟩, z.2⟩
        invFun := fun z => ⟨z.1.1, z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
    exact ((gn_holds₂ k _ _ _ (h0 V0 rfl)).1 (RingEquiv.refl k) φ (fun _ => rfl) g).2 rfl
  have hfr : ∀ (O : Place k K1) (d : Q), ProfiniteSurfaceGroupLocal.MapsPlaceTo (gal_res T.af K1 hst) d O O → d = 1 := fun O d h => by
    obtain ⟨z, hz⟩ : ∃ z, z ∉ O.1 := by
      by_contra hc
      exact O.2.2 (top_le_iff.1 fun z _ => not_not.1 fun h => hc ⟨z, h⟩)
    obtain ⟨W, hW⟩ := (hm z).1 z.2
    refine hone d fun V => (inf_le_left : V ⊓ W ≤ V) ?_
    refine (hL (V ⊓ W)).2 ⟨O.1.comap (inclusion (hYK (V ⊓ W))).toRingHom, fun c => O.2.1 c, fun ht => hz ?_⟩ d
      fun w => h (inclusion (hYK (V ⊓ W)) w)
    have : (⟨z, hY inf_le_right hW⟩ : Y (V ⊓ W)) ∈ O.1.comap (inclusion (hYK (V ⊓ W))).toRingHom := by
      rw [ht]; trivial
    exact this
  let T1 : BranchedGaloisCover k Q :=
    { KK := K1
      af := gal_res T.af K1 hst
      lin := ⟨hc1, fun z => by simpa only [Subtype.ext_iff, gal_res_coe] using T.lin.2 z⟩
      inj := (injective_iff_map_eq_one _).2 fun d hd => hone d fun V => ((hF V).2.1 d).1 fun z hz => by
        have := gal_res_coe T.af K1 hst d ⟨z, hYK V hz⟩
        rw [hd] at this
        exact this.symm
      curveCondition := ⟨g, hG⟩
      ram := ⟨∅, fun O d hd h => absurd (hfr O d h) hd⟩ }
  exact ⟨K1, T1, K1.val, ⟨hG, hfr⟩, fun d z => rfl, fieldRange_val K1⟩
end ProPGrothendieck.ProSigmaSurfaceGroups
