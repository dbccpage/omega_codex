import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.Statements

noncomputable section
namespace ProPGrothendieck.ProSigmaFreeGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck.L0 (Qb)
section
variable {k Q KK : Type} [Field k] [Group Q] [Field KK] [Algebra k KK] {af : Q →* RingAut KK}

theorem exists_place_intermediate_restrict {M B : Type} [Field M] [Field B] [Algebra k M] [Algebra k B] (ι : M → B) (b : B →ₐ[k] KK) (O : Place k KK) (W : Place k M)
    (h : ∀ x, x ∈ W.1 ↔ b (ι x) ∈ O.1) : ∃ P : Place k B, ∀ z, z ∈ P.1 ↔ b z ∈ O.1 := by
  refine ⟨⟨O.1.comap (b : B →+* KK), fun c => ?_, fun e => W.2.2 (top_unique fun x _ => (h x).2 ?_)⟩, fun _ => Iff.rfl⟩
  · show b _ ∈ O.1
    rw [b.commutes]; exact O.2.1 c
  · have : ι x ∈ O.1.comap (b : B →+* KK) := by rw [e]; trivial
    exact this

theorem action_mem_iff_of_stable {A : Set KK} (h : ∀ d, ∀ y ∈ A, af d y ∈ A) (d : Q) (y : KK) : af d y ∈ A ↔ y ∈ A :=
  ⟨fun H => quo_can (af := af) d y ▸ h d⁻¹ _ H, h d y⟩

variable [CharZero k] [IsAlgClosed k]
theorem galois_levelTower_fixed_and_stabilizer (rhs : GaloisOfSmallEulerCharacteristic) {M B : Type} [Field M] [Field B] [Algebra k M] [Algebra k B] (ι : M →ₐ[k] B) (b : B →ₐ[k] KK) (V : Subgroup Q)
    {g n c : ℕ} {S : Finset (Place k M)} {S' : Finset (Place k B)} (hM : IsFunctionFieldOfGenus k M g) (hB : IsFunctionFieldOfGenus k B n) (h0 : 0 < c) (h1 : c + 2 ≤ 2 * g + S.card)
    (h2 : 2 * n + S'.card ≤ V.index * c + 2) (hS : ∀ O : Place k B, ∀ W ∈ S, (∀ x, x ∈ W.1 ↔ ι x ∈ O.1) → O ∈ S')
    (hf : ∀ d x, af d (b (ι x)) = b (ι x)) (hs : ∀ d, ∀ y ∈ Set.range b, af d y ∈ Set.range b) (hV : ∀ d, (∀ z, af d (b z) = b z) ↔ d ∈ V) :
    (∀ z, (∀ d, af d (b z) = b z) → ∃ x, ι x = z) ∧
      ∀ (O : Place k KK) (W : Place k M) d, (∀ x, x ∈ W.1 ↔ b (ι x) ∈ O.1) → W ∉ S → ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O → d ∈ V := by
  let _ : Algebra M B := ι.toRingHom.toAlgebra
  have : IsScalarTower k M B := .of_algebraMap_eq fun c => (ι.commutes c).symm
  obtain ⟨y, hy⟩ : ∃ y : M, Transcendental k y := by
    obtain ⟨_, _, _, -⟩ := hM
    exact ⟨_, (transcendental_algebraMap_iff (algebraMap (RatFunc k) M).injective).2 RatFunc.transcendental_X⟩
  have : FiniteDimensional M B := (finiteDimensional_and_genus_of_subfield_ne_bot hB y fun h => by
    obtain ⟨c, hc⟩ := mem_bot.1 h
    rw [IsScalarTower.algebraMap_apply k M B] at hc
    exact hy ((algebraMap M B).injective hc ▸ isAlgebraic_algebraMap c)).1
  have ib : Function.Injective b := (b : B →+* KK).injective
  choose ψ hψ using fun d => exists_ringAut_restrict_of_mem_range_iff (b : B →+* KK) (af d) (action_mem_iff_of_stable hs d)
  replace hψ : ∀ d z, b (ψ d z) = af d (b z) := hψ
  let φ : Q →* Gal(B/M) := MonoidHom.mk' (fun d => AlgEquiv.ofRingEquiv (f := ψ d) fun x => ib ((hψ d _).trans (hf d x)))
    fun d e => AlgEquiv.ext fun z => ib (by
      show b (ψ _ z) = b (ψ d (ψ e z))
      rw [hψ, hψ, hψ, quo_app])
  have hk : φ.ker = V := by
    ext d
    rw [← hV, MonoidHom.mem_ker]
    exact ⟨fun h z => (hψ d z).symm.trans (congrArg b (AlgEquiv.ext_iff.1 h z)), fun h => AlgEquiv.ext fun z => ib ((hψ d z).trans (h z))⟩
  have hi : V.index = Nat.card φ.range := by rw [← hk, Subgroup.index_ker]
  obtain ⟨a1, a2, a3⟩ := rhs k M B g n V.index c S S' hM hB h0 h1 h2 (fun O W hW e => hS O W hW fun x => by rw [← e]; rfl)
    (hi ▸ Subgroup.card_le_card_group _)
  have hr : φ.range = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [a1, hi])
  refine ⟨fun z h => (IsGalois.mem_range_algebraMap_iff_fixed (F := M) z).2 fun s => ?_, fun O W d h hW hd => ?_⟩
  · obtain ⟨d, rfl⟩ := MonoidHom.range_eq_top.1 hr s
    exact ib ((hψ d z).trans (h d))
  · obtain ⟨P, hP⟩ := exists_place_intermediate_restrict ι b O W h
    obtain e | ⟨W', o, e⟩ := a3 P (φ d) fun z => by
      rw [hP, hP, hd]
      exact (hψ d z).symm ▸ Iff.rfl
    · exact hk ▸ e
    · refine absurd ?_ hW
      rwa [show W = W' from Subtype.ext (SetLike.ext fun x => by rw [h, ← hP, ← e]; rfl)]

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  {V : Subgroup Q} {q : V →* F} {U : BranchedGaloisCover k F} {θ : U.KK →ₐ[k] KK} (hq : Function.Surjective q) (he : ∀ v z, θ (U.af (q v) z) = af v (θ z))
include hq he

omit [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem mem_fixedField_iff_forall_fixes (z : U.KK) : z ∈ fx k U.af ⊤ ↔ ∀ v ∈ V, af v (θ z) = θ z := by
  rw [quo_mem U.lin.1]
  refine ⟨fun h v hv => (he ⟨v, hv⟩ z).symm.trans (congrArg θ (h _ trivial)), fun h d _ => ?_⟩
  obtain ⟨v, rfl⟩ := hq d
  exact (θ : U.KK →+* KK).injective ((he v z).trans (h v v.2))

theorem quotient_acts_faithfully_on_levelCurve (nV : V.Normal) (hs : ∀ d, ∀ y ∈ Set.range θ, af d y ∈ Set.range θ)
    (hc : ∀ s : Q, (∀ u u' : V, (u' : Q) = s * u * s⁻¹ → q u' = q u) → s ∈ V) :
    (∀ d, ∀ y ∈ Set.range (θ.comp (fx k U.af ⊤).val), af d y ∈ Set.range (θ.comp (fx k U.af ⊤).val)) ∧
      ∀ d, (∀ z : fx k U.af ⊤, af d (θ z) = θ z) ↔ d ∈ V := by
  refine ⟨?_, fun d => ⟨fun H => ?_, fun hd z => (mem_fixedField_iff_forall_fixes hq he _).1 z.2 d hd⟩⟩
  · rintro d _ ⟨z, rfl⟩
    obtain ⟨w, hw⟩ := hs d _ ⟨z, rfl⟩
    refine ⟨⟨w, (mem_fixedField_iff_forall_fixes hq he _).2 fun v hv => ?_⟩, hw⟩
    rw [hw]
    conv_rhs => rw [← (mem_fixedField_iff_forall_fixes hq he _).1 z.2 _ (nV.conj_mem' v hv d)]
    rw [← quo_app, ← quo_app]
    simp [mul_assoc]
  · have ij : Function.Injective θ := (θ : U.KK →+* KK).injective
    obtain ⟨ψ, hψ⟩ := exists_ringAut_restrict_of_mem_range_iff (θ : U.KK →+* KK) (af d) (action_mem_iff_of_stable hs d)
    replace hψ : ∀ z, θ (ψ z) = af d (θ z) := hψ
    obtain ⟨x, -, rfl⟩ := ((ga_holds₂ k F U).2.1 ⊤ isOpen_univ).2.2 ψ fun z hz => ij ((hψ z).trans (H ⟨z, hz⟩))
    obtain ⟨u, rfl⟩ := hq x
    have h1 : ∀ z, af ((u : Q)⁻¹ * d) (θ z) = θ z := fun z => by rw [quo_app, ← hψ, he, quo_can]
    exact (V.mul_mem_cancel_left (inv_mem u.2)).1 (hc _ fun w w' e => U.inj (RingEquiv.ext fun z => ij (by
      rw [he, e, ← h1 z, ← quo_app, inv_mul_cancel_right, quo_app, ← he, h1])))
end

theorem allGaloisProSigmaFreeSolutionOfFamily_of_branchPoints (lv : aLV) (typ : MaximalTowerBranchPoints) (rhs : GaloisOfSmallEulerCharacteristic) (csp : PlacesOverCuspsAreCusps) : ProSigmaFreeGroups.allGaloisProSigmaFreeSolutionOfFamily := by
  classical
  intro p _ P k _ _ _ Q _ _ _ _ _ _ r fq hι T Z ⟨hZ, hF⟩
  obtain ⟨-, -, ⟨_, hr, -⟩, -⟩ := id fq
  let V0 : OpenNormalSubgroup Q := { toOpenSubgroup := ⊤, isNormal' := Subgroup.normal_top }
  have : Nonempty (OpenNormalSubgroup Q) := ⟨V0⟩
  have hdir : Directed (· ≤ ·) Z := fun V W => ⟨V ⊓ W, hZ inf_le_left, hZ inf_le_right⟩
  set K1 := ⨆ V, Z V with hK
  have hm : ∀ z, z ∈ K1 ↔ ∃ V, z ∈ Z V := fun z => by
    rw [← SetLike.mem_coe, hK, coe_iSup_of_directed hdir]; simp
  have hst : ∀ d, ∀ z ∈ K1, T.af d z ∈ K1 := fun d z hz => by
    obtain ⟨V, hV⟩ := (hm z).1 hz
    exact (hm _).2 ⟨V, (hF V).1 d z hV⟩
  obtain ⟨af, ha⟩ : ∃ af : Q →* RingAut K1, ∀ d z, (af d z : T.KK) = T.af d z := ⟨_, gal_res_coe T.af K1 hst⟩
  have hl : ProfiniteSurfaceGroupLocal.Lin k af := ⟨fun d c => Subtype.ext ((ha d _).trans (T.lin.1 d c)), fun z => by simpa only [Subtype.ext_iff, ha] using T.lin.2 z⟩
  have hF' : ∀ V : OpenNormalSubgroup Q, ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : CompactSpace F)
      (_ : T2Space F) (_ : TotallyDisconnectedSpace F) (q : V.toSubgroup →* F) (U : BranchedGaloisCover k F) (θ : U.KK →ₐ[k] K1), ProfiniteSurfaceGroupLocal.Up p V.toSubgroup q ∧
      Max U (rk V.toSubgroup r) ∧ (∀ y, y ∈ Set.range θ ↔ y.1 ∈ Z V) ∧ ∀ v z, θ (U.af (q v) z) = af v (θ z) := fun V => by
    obtain ⟨-, F, _, _, _, _, _, _, q, U, θ, a, b, c, d⟩ := hF V
    obtain ⟨θ1, h1⟩ := exists_algHom_lift_of_forall_mem_range K1.val θ fun z => ⟨⟨θ z, (hm _).2 ⟨V, c ▸ ⟨z, rfl⟩⟩⟩, rfl⟩
    replace h1 : ∀ z, (θ1 z : T.KK) = θ z := h1
    refine ⟨F, _, _, ‹_›, ‹_›, ‹_›, ‹_›, q, U, θ1, a, b, fun y => ?_, fun v z => Subtype.ext (by rw [ha, h1, h1, d])⟩
    rw [← c]
    exact exists_congr fun z => by rw [Subtype.ext_iff, h1]; rfl
  obtain ⟨F0, _, _, _, _, _, _, q0, U0, θ0, up0, mx0, rg0, he0⟩ := hF' V0
  have fr0 := (lv p P Q F0 r fq _ q0 V0.isOpen' V0.isNormal' up0).1
  obtain ⟨g, S, gn0, s0, s1, hS⟩ := typ p k F0 _ U0 fr0 hι mx0
  rw [rk, show V0.toSubgroup.index = 1 from Subgroup.index_top] at s1
  let a := θ0.comp (fx k U0.af ⊤).val
  have hf : ∀ d x, af d (a x) = a x := fun d x => (mem_fixedField_iff_forall_fixes up0.2.1 he0 _).1 x.2 d trivial
  have hL : ∀ V : OpenNormalSubgroup Q, (∀ d, (∀ z, af d z = z) → d ∈ V) ∧ (∀ z : K1, z.1 ∈ Z V → (∀ d, af d z = z) → ∃ x, a x = z) ∧
      ∀ (O : Place k K1) (W : Place k _) d, (∀ x, x ∈ W.1 ↔ a x ∈ O.1) → W ∉ S → ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O → d ∈ V := fun V => by
    obtain ⟨F, _, _, _, _, _, _, q, U, θ, up, mx, rg, he⟩ := hF' V
    obtain ⟨fr, hc⟩ := lv p P Q F r fq _ q V.isOpen' V.isNormal' up
    obtain ⟨n, S', gn, -, t1, hS'⟩ := typ p k F _ U fr hι mx
    obtain ⟨f1, f2⟩ := quotient_acts_faithfully_on_levelCurve up.2.1 he V.isNormal' (fun d y hy => (rg _).2 (ha d y ▸ (hF V).1 d _ ((rg y).1 hy))) hc
    have le : V.toSubgroup ≤ V0.toSubgroup := fun _ _ => trivial
    have ij : Function.Injective θ := (θ : U.KK →+* K1).injective
    obtain ⟨j, hj⟩ := exists_algHom_lift_of_forall_mem_range θ θ0 fun z => (rg _).2 (hZ (show V ≤ V0 from le) ((rg0 _).1 ⟨z, rfl⟩))
    obtain ⟨ι, hi⟩ := exists_algHom_lift_of_forall_mem_range (fx k U.af ⊤).val (j.comp (fx k U0.af ⊤).val) fun x =>
      ⟨⟨j x, (mem_fixedField_iff_forall_fixes up.2.1 he _).2 fun v _ => by rw [hj]; exact hf v x⟩, rfl⟩
    have hb : ∀ x, θ.comp (fx k U.af ⊤).val (ι x) = a x := fun x => (congrArg θ (hi x)).trans (hj _)
    have : CompactSpace V0.toSubgroup := isCompact_iff_compactSpace.1 isCompact_univ
    have hD : IsOpen ((q0.comp (Subgroup.inclusion le)).range : Set F0) := by
      convert q0.isOpenMap_of_sigmaCompact up0.2.1 up0.1 _ (V.isOpen'.preimage continuous_subtype_val) using 1
      ext x
      exact ⟨fun ⟨w, e⟩ => ⟨_, w.2, e⟩, fun ⟨v, hv, e⟩ => ⟨⟨v, hv⟩, e⟩⟩
    obtain ⟨o1, o2⟩ := galois_levelTower_fixed_and_stabilizer (c := r - 1) (S := S) (S' := S') rhs ι (θ.comp (fx k U.af ⊤).val) V.toSubgroup gn0 gn (by omega) (by omega)
      t1.le (fun O' W hW h => by
        obtain ⟨O, hO⟩ := (ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k _ F U.KK U.af (fx k U.af ⊤).val U.lin fun z =>
          ⟨fun H => ⟨⟨z, (quo_mem U.lin.1 _ z).2 fun d _ => H d⟩, rfl⟩, fun ⟨m, e⟩ d => e ▸ (quo_mem U.lin.1 _ _).1 m.2 d trivial⟩).1 O'
        have h1 : ∀ z, z ∈ O'.1 ↔ (z : U.KK) ∈ O.1 := fun z => by rw [← hO]; rfl
        have h2 : ∀ x, x ∈ W.1 ↔ j x ∈ O.1 := fun x => by rw [h, h1, show (ι x : U.KK) = j x from hi x]
        obtain ⟨O0, h3⟩ := exists_place_intermediate_restrict Subtype.val j O W h2
        obtain ⟨d, d1, d2⟩ := (hS O0 W fun x => by rw [h2, h3]).1 hW
        exact (hS' O O' h1).2 (csp k F0 F _ _ q U0 U j hD up.2.1 (fun v z => ij (by rw [he, hj, hj]; exact he0 _ z)) O0 O d h3
          (fun o => d1 ((allFreeProPSchreier_holds p F0 _ fr0).1 d o)) d2)) (fun d x => by rw [hb, hf]) f1 f2
    refine ⟨fun d h => (f2 d).1 fun z => h _, fun z hz h => ?_, fun O W d h => o2 O W d fun x => by rw [hb, h]⟩
    obtain ⟨y, rfl⟩ := (rg z).2 hz
    obtain ⟨x, hx⟩ := o1 ⟨y, (mem_fixedField_iff_forall_fixes up.2.1 he _).2 fun v _ => h v⟩ h
    exact ⟨x, by rw [← hb, hx]; rfl⟩
  have hone : ∀ d : Q, (∀ V : OpenNormalSubgroup Q, d ∈ V) → d = 1 := fun d h => by
    by_contra hne
    obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isOpen_compl_singleton (x := d)) (fun e => hne (Set.mem_singleton_iff.1 e).symm)
    exact hV (h V) rfl
  have fi : ProfiniteSurfaceGroupLocal.Fix af a := fun z => ⟨let ⟨V, hV⟩ := (hm z).1 z.2; (hL V).2.1 z hV, fun ⟨x, e⟩ d => e ▸ hf d x⟩
  have e : (fx k U0.af ⊤).map θ0 = fx k af ⊤ := SetLike.ext fun z => by
    rw [quo_mem hl.1, IntermediateField.mem_map]
    exact ⟨fun ⟨x, hx, e⟩ d _ => e ▸ hf d ⟨x, hx⟩, fun h => let ⟨x, e⟩ := (fi z).1 fun d => h d trivial; ⟨x, x.2, e⟩⟩
  have hG : IsFunctionFieldOfGenus k (fx k af ⊤) g :=
    let E := ((fx k U0.af ⊤).equivMap θ0).trans (equivOfEq e)
    ((gn_holds₂ k _ _ _ gn0).1 (RingEquiv.refl k) E.toRingEquiv E.commutes g).2 rfl
  obtain ⟨b1, b2, b3⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k _ Q K1 af a hl fi
  choose f hf' using b1
  have ram : ∀ O d, d ≠ 1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O → ∃ O0 ∈ S.image f, ∃ x, ProfiniteSurfaceGroupLocal.MapsPlaceTo af x O0 O := fun O d hd h => by
    obtain ⟨W, hW⟩ := b2 O
    exact ⟨f W, Finset.mem_image_of_mem f (by_contra fun o => hd (hone d fun V => (hL V).2.2 O W d (fun x => by rw [← hW]; rfl) o h)),
      (b3 _ _).1 ((hf' W).trans hW.symm)⟩
  let T1 : BranchedGaloisCover k Q :=
    { KK := K1, af := af, lin := hl, curveCondition := ⟨g, hG⟩, ram := ⟨_, ram⟩
      inj := (injective_iff_map_eq_one _).2 fun d hd => hone d fun V => (hL V).1 d fun z => by rw [hd]; rfl }
  have := Finset.card_image_le (s := S) (f := f)
  exact ⟨T1, K1.val, ⟨g, S.image f, hG, s0.image f, show 2 * g + (S.image f).card ≤ r + 1 by omega, ram⟩, ha, fieldRange_val K1⟩

example (p : ℕ) [Fact p.Prime] (P : Set ℕ) (k Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] (r : ℕ) :
    (∀ (T : BranchedGaloisCover k Q) (_ : k →+* Qb p) (Z : OpenNormalSubgroup Q → IntermediateField k T.KK) (K1 : IntermediateField k T.KK), IsFreeProSigmaOfRank p P Q r →
      (∀ V W, V ≤ W → ∀ z ∈ Z W, z ∈ Z V) → (∀ V d, Set.MapsTo (T.af d) (Z V) (Z V)) → (∀ L, K1 ≤ L ↔ ∀ V, Z V ≤ L) →
      (∀ V, ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (U : BranchedGaloisCover k F) (θ : U.KK →ₐ[k] T.KK) (q : V.toSubgroup →* F),
        (IsTopologicalGroup F ∧ CompactSpace F ∧ T2Space F ∧ TotallyDisconnectedSpace F) ∧ (∀ y, y ∈ Z V ↔ ∃ z, θ z = y) ∧
        (∀ z v hv, T.af v (θ z) = θ (U.af (q ⟨v, hv⟩) z)) ∧ ProfiniteSurfaceGroupLocal.Up p _ q ∧ Max U (V.toSubgroup.index * (r - 1) + 1)) →
      ∃ (T1 : BranchedGaloisCover k Q) (i : T1.KK →ₐ[k] T.KK), (∀ y, y ∈ K1 ↔ ∃ z, i z = y) ∧ (∀ z d, T.af d (i z) = i (T1.af d z)) ∧ Max T1 r) ↔ ProSigmaFreeGroups.GaloisProSigmaFreeSolutionOfFamily p P k Q r := by
  constructor
  · rintro H fq ⟨ι⟩ T Z ⟨a, b⟩
    obtain ⟨T1, i, x, y, z⟩ := H T ι Z _ fq (fun _ _ h _ o => a h o) (fun V d => (b V).1 d) (fun _ => iSup_le_iff) fun V =>
      let ⟨F, _, _, i1, i2, i3, i4, q, U, θ, c, d, e, f⟩ := (b V).2
      ⟨F, _, _, U, θ, q, ⟨i1, i2, i3, i4⟩, fun _ => e ▸ Iff.rfl, fun z v hv => (f ⟨v, hv⟩ z).symm, c, d⟩
    exact ⟨T1, i, z, fun d w => (y w d).symm, SetLike.ext fun w => (x w).symm⟩
  · intro H T ι Z K1 fq a b c d
    obtain rfl : K1 = ⨆ V, Z V := eq_of_forall_ge_iff fun L => (c L).trans iSup_le_iff.symm
    obtain ⟨T1, i, x, y, z⟩ := H fq ⟨ι⟩ T Z ⟨fun V W h => a V W h, fun V => ⟨fun s => b V s,
      let ⟨F, _, _, U, θ, q, ⟨i1, i2, i3, i4⟩, e, f, g, h⟩ := d V
      ⟨F, _, _, i1, i2, i3, i4, q, U, θ, g, h, SetLike.ext fun w => (e w).symm, fun v w => (f w v v.2).symm⟩⟩⟩
    exact ⟨T1, i, fun _ => z ▸ Iff.rfl, fun w s => (y s w).symm, x⟩
end ProPGrothendieck.ProSigmaFreeGroups
