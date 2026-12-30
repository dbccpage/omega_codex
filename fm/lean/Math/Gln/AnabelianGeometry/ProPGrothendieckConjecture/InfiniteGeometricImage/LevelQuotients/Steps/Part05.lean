import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.Steps.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.MarkStabilizer

noncomputable section
namespace ProPGrothendieck.SO.M
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃ ProPGrothendieck.IR
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
set_option maxHeartbeats 400000 in
theorem exists_padicInertia_level_iff (xx : OneExponentOnOpenPart) (nf : FamilyOfFiniteOrbit) (lv : ExistsDeepLevels₂) (hx : MarkExponentIsMultiplier) (tq : InfiniteOrderOffCusps) (b0 : B0) (a1 : A1) (a3 : A3) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K] (hp : p ≠ 2) : MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q E _ _ F _ _ _ _ _ _ j π => ∀ g n (a b : Fin g → Q) (x : Fin (n + 1) → Q),
    AbsoluteGrothendieck.CuspedSurfaceGroupWeights.MarkSys p a b x → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → (∀ e, ∀ y ∈ ⋃₀ MarkedSurfaceGroups.In x, e * j y * e⁻¹ ∈ j '' ⋃₀ MarkedSurfaceGroups.In x) → (j.range ⊔ Subgroup.centralizer (j.range : Set E)).relIndex ((Ge F).comap π) = 0 →
    (∀ (v : E →* ℤ_[p]ˣ) (u : _ → Multiplicative ℤ_[p] →* Q), Continuous v → j.range ≤ v.ker → (∀ c, Continuous (u c) ∧ u c (.ofAdd 1) = x c ∧ ∀ᶠ e in 𝓝 1, ∃ q, e * j (x c) * e⁻¹ = j (q * u c (.ofAdd (v e)) * q⁻¹)) → ∀ e, π e ∈ Ge F → IsOfFinOrder (v e)) →
      IR.IsHyperbolicCurveGroup p {p} (MarkedSurfaceGroups.In x) ∧ (∃ l : ProPLevel p (⋃₀ MarkedSurfaceGroups.In x), IR.HasInfiniteOuterImageOnLevel j π l) ∧ ((∀ U : OpenSubgroup Q, ∃ l : ProPLevel p (⋃₀ MarkedSurfaceGroups.In x), l.O.toOpenSubgroup ≤ U ∧ IR.HasInfiniteOuterImageOnLevel j π l ∧ NoFiniteCyclicOrbitOnLevel j l) ↔ MarkedSurfaceGroups.NoFiniteOrbitOffMarks x j) := by
  rintro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl cj ij cπ sπ hk ur g n a b x ms pro kp inf fo
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : T2Space Q := .of_injective_continuous ij cj
  have : j.range.Normal := hk ▸ inferInstance
  let φ := MonoidHom.ofInjective ij
  obtain ⟨κ, hκ⟩ : ∃ κ : E →* MulAut Q, ∀ e q, j (κ e q) = e * j q * e⁻¹ :=
    ⟨(MulAut.congr φ.symm).toMonoidHom.comp MulAut.conjNormal, fun e q => congrArg Subtype.val (φ.apply_symm_apply (MulAut.conjNormal e (φ q)))⟩
  have ex : TowerLevels₃.IsGaloisExtensionBy j π κ := ⟨cj, ij, cπ, by rw [MonoidHom.range_eq_top.2 sπ]; exact isOpen_univ, hk, hκ⟩
  have kc := continuous_action_of_isGaloisExtensionBy ex
  have pp : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Q := fun U o _ => pro ⟨U, o⟩
  obtain ⟨Y, i, i', r, t, o, db, one⟩ := MarkedSurfaceGroups.doubleExists_holds p Q g n a b x hp pp ms
  choose _ u cu u1 _ using fun c => AbsoluteGrothendieck.MarkedGraphOfGroups.exists_padicPower pp (x c) 1
  let M : MarkedSurfaceGroups.MarkedGroupWithDouble p := ⟨Q, g, n, a, b, x, u, Y, i, i', r, t, o, pp, ms, fun c => ⟨cu c, u1 c⟩, db, one⟩
  have kq : IsStableUnderAction κ (⋃₀ MarkedSurfaceGroups.In x) := fun e y m => let ⟨_, a, b⟩ := kp e y m; ij (b.trans (hκ e y).symm) ▸ a
  obtain ⟨rf, N₀, lv⟩ := lv p M
  have cκ : Continuous fun z : E × Q => κ z.1 z.2 := (cj.isClosedEmbedding ij).isInducing.continuous_iff.2 (by simp only [Function.comp_def, hκ]; fun_prop)
  have mm : ∀ e y S, e * j y * e⁻¹ ∈ Subgroup.map j S ↔ κ e y ∈ S := fun e y S => by rw [← hκ, Subgroup.mem_map_iff_mem ij]
  have kj : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun y => ij (by rw [hκ]; simp)
  obtain ⟨V₀, v, cv, v1, v2⟩ := xx p M E κ cκ kq
  replace fo := fo v u cv (by rintro _ ⟨q, rfl⟩; exact (v1 _ ⟨q, (kj q).symm⟩).2) fun c => ⟨cu c, u1 c, mem_of_superset (V₀.isOpen.mem_nhds V₀.one_mem) fun e m => (v2 e m).1.elim fun τ w => ⟨τ c, (hκ _ _).symm.trans (congrArg j (w.2 c))⟩⟩
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K (A : Set Ω))
  have := Ge_normal₃ (adjoin K (A : Set Ω))
  obtain ⟨G, nG, cG, lG, jG, b1, dn⟩ : ∃ G : Subgroup E, G.Normal ∧ IsClosed (G : Set E) ∧ G ≤ (Ge _).comap π ∧ (∀ q, j q ∈ G) ∧ (∀ e ∈ G, ∃ τ, M.RaisesMarksToPower (κ e) 1 τ) ∧ ∀ H : Subgroup E, H.relIndex ((Ge _).comap π) = 0 → H.relIndex G = 0 :=
    ⟨V₀.toSubgroup ⊓ _, inferInstance, V₀.isClosed.inter ((isCompact_iff_compactSpace.2 (compactSpace_Ge _)).isClosed.preimage cπ), inf_le_right, fun q => ⟨(v1 _ ⟨q, (kj q).symm⟩).1, show π (j q) ∈ Ge _ by rw [show π (j q) = 1 from hk.ge ⟨_, rfl⟩]; exact one_mem _⟩,
      fun e m => (v2 e m.1).2 (fo e m.2) ▸ (v2 e m.1).1, fun H w => by_contra fun z => Subgroup.relIndex_ne_zero_trans z (by
        have := V₀.toSubgroup.finiteIndex_of_finite_quotient
        rw [Subgroup.inf_relIndex_right]; exact Subgroup.FiniteIndex.index_ne_zero) w⟩
  obtain ⟨l₀, iv⟩ : ∃ l : ProPLevel p (⋃₀ MarkedSurfaceGroups.In x), IR.HasInfiniteOuterImageOnLevel j π l := by
    by_contra z
    obtain ⟨N₁, a1⟩ := a1 p M
    have : CompactSpace G := isCompact_iff_compactSpace.1 cG.isCompact
    refine a3 p M G _ (j.codRestrict G jG) (κ.comp G.subtype) (π.comp G.subtype) (cj.subtype_mk _) (fun _ _ e => ij (congrArg Subtype.val e)) (cπ.comp continuous_subtype_val)
      (SetLike.ext fun e => ⟨fun m => (hk.le m).imp fun _ => Subtype.ext, fun ⟨q, m⟩ => hk.ge ⟨q, congrArg Subtype.val m⟩⟩) (fun e q => Subtype.ext (hκ e q)) (fun e => b1 e e.2) (fun N => ?_) ?_
    · obtain ⟨O, le, cr⟩ := exists_characteristic_level_le ms pp (N ⊓ N₀ ⊓ N₁)
      obtain ⟨l, rfl⟩ := lv O fun y m => (le m).1.2
      have ko : IsStableUnderAction κ l.O := fun e => cr.2 _ (kc e)
      obtain ⟨α, ha⟩ := exists_action_on_level₂ l kc kq ko
      have fi : ((MulAut.conj.range.comap α).subgroupOf G).FiniteIndex := ⟨fun w => z ⟨l, (hasInfiniteOuterImageOnLevel_iff π fun e d => (inducesOnLevel_iff ij hκ e d).trans ((ha e).2 d)).2 ⟨cr, by rw [← Subgroup.relIndex_comap]; exact Subgroup.relIndex_eq_zero_of_le_right lG w⟩⟩⟩
      have cl : IsClosed {e : G | ∃ d : l.Y.Q, ∀ s : l.O.toSubgroup, l.q ⟨_, ko e _ s.2⟩ = d * l.q s * d⁻¹} := by
        convert isClosedMap_fst_of_compactSpace {w : G × l.Y.Q | ∀ s : l.O.toSubgroup, l.q ⟨_, ko w.1 _ s.2⟩ = w.2 * l.q s * w.2⁻¹} (by
          rw [Set.ofPred_forall]
          exact isClosed_iInter fun s => isClosed_eq (l.con.comp ((cκ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const)).subtype_mk _)) (by fun_prop)) using 1
        exact Set.ext fun e => ⟨fun ⟨d, w⟩ => ⟨(e, d), w, rfl⟩, fun ⟨w, c, d⟩ => ⟨w.2, d ▸ c⟩⟩
      have ac : ∀ e (s : l.O.toSubgroup), l.q ⟨_, ko e _ s.2⟩ = α e (l.q s) := fun e s => ((ha e).2 _).2 rfl s _ rfl
      refine ⟨_, fun y m => (le m).1.1, ?_⟩
      filter_upwards [(((MulAut.conj.range.comap α).subgroupOf G).isOpen_of_isClosed_of_finiteIndex (by
        convert cl using 1
        exact Set.ext fun e => ⟨fun ⟨d, w⟩ => ⟨d, fun s => (ac _ s).trans (DFunLike.congr_fun w _).symm⟩, fun ⟨d, w⟩ => ⟨d, MulEquiv.ext (l.sur.forall.2 fun s => (w s).symm.trans (ac _ s))⟩⟩)).mem_nhds (one_mem _),
        isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : G)) (P := fun e y => y⁻¹ * κ e y ∈ l.O) fun y _ => (l.O.isOpen.preimage (continuous_snd.inv.mul (cκ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))).mem_nhds (by simp)] with e ⟨d, w⟩ c
      exact a1 l (fun y m => (le m).2) _ _ d (b1 e e.2).choose_spec (c · trivial) (((ha e).2 _).2 (congrArg _ w))
    rw [MonoidHom.range_comp, Subgroup.range_subtype, ← Subgroup.relIndex_comap]
    refine Subgroup.relIndex_eq_zero_of_le_left (fun e ⟨q, w⟩ => ?_) (dn _ inf)
    rw [← mul_inv_cancel_left (j q) e]
    refine Subgroup.mul_mem_sup ⟨q, rfl⟩ ?_
    rintro _ ⟨y, rfl⟩
    rw [eq_comm, ← mul_inv_eq_iff_eq_mul, mul_inv_rev, inv_inv, mul_assoc _ e, mul_assoc, ← mul_assoc (e * j y), ← hκ, ← w]
    simp [mul_assoc]
  refine ⟨rf, ⟨l₀, iv⟩, fun c y my ny U => by_contra fun z => ?_, fun nc U => by_contra fun z => ?_⟩
  · simp only [not_exists, not_and, not_forall, not_not, mm] at z
    obtain ⟨N, hN⟩ := tq p M y ny
    obtain ⟨l, le, ⟨cr, -⟩, f⟩ := c N.toOpenSubgroup
    have := l.O.toSubgroup.quotient_finite_of_isOpen cr.1
    obtain ⟨V, w⟩ := mk_op cκ y cr.1 (fun e => cr.2 _ (kc e)) (mem_of_superset (U.isOpen.mem_nhds U.one_mem) z)
    have m := l.O.toSubgroup.pow_index_mem y
    obtain ⟨e, v, d, d1, d2⟩ := f _ (hN l le ⟨_, m⟩ _ Subgroup.index_ne_zero_of_finite rfl) V
    obtain ⟨q, q1, q2⟩ := w e v
    replace q2 := pow_mem_cyc_pow q2 l.O.toSubgroup.index
    rw [← map_pow, conj_pow] at q2
    refine d2 (l.q ⟨q, q1⟩) ?_
    rw [← d1 _ ⟨_, cr.2 _ (kc e) _ m⟩ (hκ _ _), ← map_inv, ← map_mul, ← map_mul]
    refine mk_mp l.q l.con (self_mem_cyc₆ _) (IsInducing.subtypeVal.closure_eq_preimage_closure_image _ |>.ge (closure_mono ?_ q2))
    rintro _ ⟨k, rfl⟩
    exact ⟨_, ⟨k, rfl⟩, rfl⟩
  obtain ⟨α₀, a₀⟩ := exists_action_on_level₂ l₀ kc kq fun e => iv.1.2 _ (kc e)
  obtain ⟨y, my, ny, T, hT⟩ := b0 p M (V₀.toSubgroup.map κ) (by rintro _ ⟨q, rfl⟩; exact ⟨_, (v1 _ ⟨q, (kj q).symm⟩).1, kj q⟩) (by rintro _ ⟨e, m, rfl⟩; exact ⟨_, (v2 e m).1⟩) fun N => by
    obtain ⟨W, w⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one U.isOpen U.one_mem
    obtain ⟨O, le, cr⟩ := exists_characteristic_level_le ms pp (N ⊓ N₀ ⊓ (l₀.O ⊓ W))
    obtain ⟨l, rfl⟩ := lv O fun y m => (le m).1.2
    have ko : IsStableUnderAction κ l.O := fun e => cr.2 _ (kc e)
    obtain ⟨α, ha⟩ := exists_action_on_level₂ l kc kq ko
    have ad : ∀ e c, IR.InducesOnLevel j l e c ↔ c = α e := fun e d => (inducesOnLevel_iff ij hκ e d).trans ((ha e).2 d)
    have h2 := fun e m c d => hx p M l _ _ _ c (b1 e m).choose_spec (fun y => ⟨fun m => by simpa using ko e⁻¹ _ m, ko e y⟩) ((inducesOnLevel_iff ij hκ e c).1 d)
    have inf : MulAut.conj.range.relIndex (((Ge _).comap π).map α) = 0 := by
      have := ((hasInfiniteOuterImageOnLevel_iff π fun e d => (inducesOnLevel_iff ij hκ e d).trans ((a₀ e).2 d)).1 iv).2
      rw [← Subgroup.relIndex_comap] at this ⊢
      exact Subgroup.relIndex_eq_zero_of_le_left (comap_conj_range_le_of_deeper_level l₀ l (fun y m => (le m).2.1) ko (fun e => ((a₀ e).2 _).2 rfl) fun e => ((ha e).2 _).2 rfl) this
    have z' := fun f => z ⟨l, fun y m => w (le m).2.2, (hasInfiniteOuterImageOnLevel_iff π ad).2 ⟨cr, inf⟩, f⟩
    simp only [NoFiniteCyclicOrbitOnLevel, ad, exists_eq_left, not_forall, not_exists, not_and, not_not, imp_false] at z'
    obtain ⟨y, y1, V, v⟩ := z'
    have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
    have ac : ∀ e (s : l.O.toSubgroup), l.q ⟨_, ko e _ s.2⟩ = α e (l.q s) := fun e s => ((ha e).2 _).2 rfl s _ rfl
    obtain ⟨S, s1, s2, s3, s4⟩ := nf p l.Y E α G V (((continuous_id.prodMap l.con).isClosedMap.isQuotientMap (continuous_id.prodMap l.con) (Function.surjective_id.prodMap l.sur)).continuous_iff.2
      ((l.con.comp ((cκ.comp (continuous_id.prodMap continuous_subtype_val)).subtype_mk _)).congr fun z => ac z.1 z.2))
      nG cG
      (by
        rintro _ ⟨q, rfl⟩
        obtain ⟨q, rfl⟩ := l.sur q
        exact ⟨j q, jG q, MulEquiv.ext (l.sur.forall.2 fun s => by
          rw [← ac, MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul]; exact congrArg _ (Subtype.ext (DFunLike.congr_fun (kj q) s.1))) ⟩) (by rw [In, ← Subgroup.relIndex_comap]; exact dn _ (by rwa [Subgroup.relIndex_comap]))
      (fun e m => ⟨(ha e).1, h2 e m _ ((ad _ _).2 rfl)⟩) y y1 v
    exact ⟨l, fun y m => (le m).1.1, cr, S, s1, s2, s3, by rintro _ ⟨e, -, rfl⟩ s ⟨_, _⟩ rfl m; exact ac e s ▸ s4 e _ m⟩
  obtain ⟨H, c, h⟩ := mk_H cκ y (O := ⊤) isClosed_univ fun _ _ _ => trivial
  choose f f1 q f2 using fun e : V₀.toSubgroup => hT _ ⟨e, e.2, rfl⟩
  have : Finite (V₀.toSubgroup ⧸ H.subgroupOf _) := .of_injective (fun s => (⟨_, f1 s.out⟩ : T)) fun s s' w => by
    rw [← s.out_eq', ← s'.out_eq']
    have := mem_cyc_conj_iff₅.1 ((f2 s'.out).le (self_mem_cyc₆ _))
    rw [← show f s.out = f s'.out from congrArg Subtype.val w] at this
    exact QuotientGroup.eq.2 ((h _).2 ⟨κ s.out.1⁻¹ (q s'.out * (q s.out)⁻¹), trivial, by
      simpa [mul_assoc] using mk_mp (κ s.out.1⁻¹).toMonoidHom (kc _) (y := y) (by simpa using self_mem_cyc₆ y) ((f2 s.out).ge ((mem_cyc_conj_iff₅ (z := q s.out * ((q s'.out)⁻¹ * κ s'.out y * q s'.out) * (q s.out)⁻¹)).2 (by simpa [mul_assoc] using this)))⟩)
  have : H.FiniteIndex := ⟨fun o => Subgroup.relIndex_ne_zero_trans (H.subgroupOf V₀.toSubgroup).index_ne_zero_of_finite (V₀.toSubgroup.relIndex_top_right ▸ V₀.toSubgroup.index_ne_zero_of_finite :) (H.relIndex_top_right.trans o)⟩
  obtain ⟨e, m, w⟩ := nc y my ny ⟨H, H.isOpen_of_isClosed_of_finiteIndex c⟩
  obtain ⟨s, -, v⟩ := (h e).1 m
  exact w s ((mm _ _ _).2 (mem_cyc_conj_iff₅.2 v))
theorem markedSetCurveCriterion_of_familyOfFiniteOrbit (p0 : P0) (ab : SingleIrreducibleLayer.CharacterFiniteOrderOverAlgebraic) (xx : OneExponentOnOpenPart) (nf : FamilyOfFiniteOrbit) (lv : ExistsDeepLevels₂) (hx : MarkExponentIsMultiplier) (tq : InfiniteOrderOffCusps) (b0 : B0) (a1 : A1) (a3 : A3) : MarkedSetCurveCriterion := by
  rintro p _ K _ _ hp pt Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl cj ij cπ sπ hk ur g n a b x ms pro kp inf
  obtain ⟨rf, iv, h⟩ := exists_padicInertia_level_iff xx nf lv hx tq b0 a1 a3 p K hp Ω Q E _ A _ j π rfl rfl cj ij cπ sπ hk ur g n a b x ms pro kp inf fun v _ cv k _ e m => by
    have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
    have := isGalois_of_isAlgClosed_of_charZero (adjoin K (A : Set Ω))
    have : IsAlgClosure (adjoin K (A : Set Ω)) Ω := ⟨inferInstance, inferInstance⟩
    have pF := levelQuotientPoint_pt A (pt.elim id (SingleIrreducibleLayer.closureStatement_holds K).1)
    have w := π.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv sπ) ⟨v, hk ▸ k⟩
    exact w e ▸ ab p _ Ω ⟨_, (cπ.isClosedMap.isQuotientMap cπ sπ).continuous_iff.2 (cv.congr fun e => (w e).symm)⟩ hp pF.1 pF (π e) fun z o => (mem_Ge_iff_fixes_algebraic _ _).1 m z (o.tower_top K)
  exact (and_iff_left iv).symm.trans ((p0 p K hp pt Ω Q E _ A _ j π rfl rfl cj ij cπ sπ hk ur _ rf pro kp).symm.trans h)
end ProPGrothendieck.SO.M
