import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.NormalSubgroupDescentDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.MarkedCurveFamilies.FamilyTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.TowerTheorems
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FamilyAssembly
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.FixedFieldAction

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology IntermediateField ProPGrothendieck.SurfaceActionLimitTower.C ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃
section
variable {p : ℕ} [Fact p.Prime] {k Q L : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra L k] [Algebra.IsAlgebraic L k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {g : ℕ} {a b : Fin g → (⊤ : Subgroup Q)}
theorem tower_map_fixes_of_over_small (hs : IsOddProPSurfaceGroup p a b) (hi : Nonempty (k →+* PadicAlgCl p)) (T : BranchedGaloisCover k Q) (hT : T.IsFreeOnPlacesWithGenus g) (z : T.KK) : ∃ (s : Finset k) (M : OpenSubgroup Q),
    ∀ (σ : k ≃+* k) (μ : MulAut Q) φ, (∀ x ∈ s, σ x = x) → (∀ q, (μ q)⁻¹ * q ∈ M) → T.LiesOverWithActionFixing σ φ μ ∅ → φ z = z := by
  let N : OpenSubgroup Q := ⟨(MulAction.stabilizer (RingAut T.KK) z).comap T.af, T.lin.2 z⟩
  have hN : z ∈ fx k T.af N := (tower_mem_fixedField_iff T _ _).2 fun d hd => hd
  obtain ⟨N', hN'⟩ := allTowerLevelOne_holds p k Q a b hs hi T hT N
  obtain ⟨M, hM⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one (N ⊓ N').isClopen (N ⊓ N').one_mem
  have hz : z ∈ fx k T.af M.toSubgroup := (tower_mem_fixedField_iff T _ _).2 fun d hd => (hM hd).1
  obtain ⟨s, hs⟩ := act_lev allTowerSecondProperty_holds T M ⟨z, hz⟩
  refine ⟨s, M.toOpenSubgroup, fun σ μ φ he hc hφ => ?_⟩
  replace hc : ∀ q, (μ q)⁻¹ * q ∈ M.toSubgroup := hc
  obtain ⟨θ, hθ, hθz⟩ := hs σ he
  have h2 : ∀ d, μ d ∈ M.toSubgroup ↔ d ∈ M.toSubgroup := fun d =>
    ⟨fun h => by simpa using M.toSubgroup.mul_mem h (hc d), fun h => by simpa using M.toSubgroup.mul_mem h (M.toSubgroup.inv_mem (hc d))⟩
  obtain ⟨t, ht⟩ := exists_ringAut_restrict_of_range_stable (fx k T.af M.toSubgroup).val.toRingHom φ fun w => by
    have : ∀ w, w ∈ Set.range (fx k T.af M.toSubgroup).val.toRingHom ↔ w ∈ fx k T.af M.toSubgroup := fun w => ⟨fun ⟨y, h⟩ => h ▸ y.2, fun h => ⟨⟨w, h⟩, rfl⟩⟩
    rw [this, this, tower_mem_fixedField_iff, tower_mem_fixedField_iff]
    refine ⟨fun h d hd => φ.injective (by rw [hφ.2.1, h _ ((h2 d).2 hd)]), fun h d hd => ?_⟩
    obtain ⟨d, rfl⟩ := μ.surjective d
    rw [← hφ.2.1, h _ ((h2 d).1 hd)]
  replace ht : ∀ y, (t y).1 = φ y.1 := ht
  have h3 := hN' M (fun d hd => (hM hd).2) (θ.trans t.symm) ⟨fun c => t.symm_apply_eq.2 (Subtype.ext (by
      rw [ht]; exact (congrArg Subtype.val (hθ.1 c)).trans (hφ.1 c).symm)), fun q y y' hy => φ.injective (by
      have e1 := (tower_mem_fixedField_iff T _ _).1 (θ y).2 _ (hc q)
      show φ (t.symm (θ y')).1 = φ (T.af q (t.symm (θ y)).1)
      rw [hφ.2.1, ← ht, ← ht, t.apply_symm_apply, t.apply_symm_apply, hθ.2 q y y' hy]
      conv_rhs => rw [← e1, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel_left]
      rfl)⟩ ⟨z, hz⟩ hN
  have h4 : t ⟨z, hz⟩ = ⟨z, hz⟩ := (hθz.symm.trans (t.symm_apply_eq.1 h3)).symm
  exact (ht _).symm.trans (congrArg Subtype.val h4)
theorem exists_semilinear_tower_map (hS : IsOddProPSurfaceGroup p a b) (hι : Nonempty (k →+* PadicAlgCl p)) (sp : IsSubPadic p L) (T : BranchedGaloisCover k Q) (hT : T.IsFreeOnPlacesWithGenus g) (r : MulAut Q) (rc : Continuous r) (σ : k ≃+* k)
    (st : ∀ B B', ∃ c : Finset k, ∀ s : k ≃ₐ[L] k, (∀ x ∈ c, s x = x) → ∃ τ τ' κ κ', T.LiesOverWithActionFixing (fun x => σ.symm (s (σ x))) τ κ B ∧ T.LiesOverWithActionFixing s τ' κ' B' ∧ ∀ v, r (κ' v) = κ (r v)) :
    ∃ θ : T.KK →+* T.KK, (∀ c, θ (algebraMap k _ c) = algebraMap k _ (σ c)) ∧ ∀ v z, θ (T.af (r v) z) = T.af v (θ z) := by
  classical
  obtain ⟨U, J, hU, j1, j2⟩ := exists_tower_twisted_constants T hT σ
  obtain ⟨θ, h1, -⟩ := existsUnique_equivariant_algHom hS hι sp U T hU (r : Q →* Q) rc (by rw [MonoidHom.range_eq_top.2 r.surjective]; exact isOpen_univ) fun B B' => by
    obtain ⟨c, hc⟩ := st (B.image J.symm) B'
    refine ⟨c, fun s hs => ?_⟩
    obtain ⟨τ, τ', κ, κ', o, o', w⟩ := hc s hs
    let τ1 : RingAut U.KK := (J.symm.trans τ).trans J
    have t : ∀ z, τ1 (J z) = J (τ z) := fun z => congrArg (fun y => J (τ y)) (J.symm_apply_apply z)
    refine ⟨τ1, τ', κ, κ', ⟨fun c => ?_, fun d z => ?_, fun z hz => ?_⟩, o', w⟩
    · obtain ⟨c, rfl⟩ := σ.surjective c
      rw [← j1, t, o.1, j1]
      exact congrArg _ (σ.apply_symm_apply _)
    · obtain ⟨z, rfl⟩ := J.surjective z
      rw [← j2, t, t, o.2.1, j2]
    · exact (congrArg J (o.2.2 _ (Finset.mem_image_of_mem _ hz))).trans (J.apply_symm_apply z)
  exact ⟨(θ : U.KK →+* T.KK).comp J, fun c => (congrArg θ (j1 c)).trans (θ.commutes _), fun v z => (congrArg θ (j2 _ z)).trans (h1 v _)⟩
variable {F E : Type} [Field F] [Algebra F k] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
theorem exists_tower_lift (hS : IsOddProPSurfaceGroup p a b) (hι : Nonempty (k →+* PadicAlgCl p)) (sp : IsSubPadic p L) (T : BranchedGaloisCover k Q) (hT : T.IsFreeOnPlacesWithGenus g) (π : E →* (k ≃ₐ[F] k)) (μ : E →* MulAut Q) (kc : ∀ e, Continuous (μ e))
    (N : Subgroup E) [CompactSpace N] (hN : N.Normal) (ρ : N →* (k ≃ₐ[L] k)) (su : Function.Surjective ρ) (ct : Continuous ρ) (hρ : ∀ e y, ρ e y = π e y) (ev : ∀ B, ∀ᶠ n : N in 𝓝 1, ∃ τ, T.LiesOverWithActionFixing (π n) τ (μ n) B) (e : E) :
    ∃ τ, T.LiesOverWithActionFixing (π e) τ (μ e) ∅ := by
  have : CompactSpace (k ≃ₐ[L] k) := su.compactSpace ct
  have om : IsOpenMap ρ := ρ.isOpenMap_of_sigmaCompact su ct
  have km : ∀ a b x, μ a (μ b x) = μ (a * b) x := fun a b x => by rw [map_mul]; rfl
  have core : ∀ e, ∃ θ : T.KK →+* T.KK, (∀ c, θ (algebraMap k _ c) = algebraMap k _ (π e c)) ∧ ∀ v z, θ (T.af (μ e⁻¹ v) z) = T.af v (θ z) := fun e =>
    exists_semilinear_tower_map hS hι sp T hT (μ e⁻¹) (kc _) (π e).toRingEquiv fun B B' => by
      have h1 : ∀ᶠ x : N in 𝓝 1, ∃ τ, T.LiesOverWithActionFixing (π (e⁻¹ * x * e)) τ (μ (e⁻¹ * x * e)) B :=
        (((by fun_prop : Continuous fun x : N => e⁻¹ * x * e).subtype_mk fun x => hN.conj_mem' _ x.2 e).tendsto' 1 1 (Subtype.ext (by simp))).eventually (ev B)
      obtain ⟨c, hc⟩ := (mem_nhds_one_galois_iff_exists_finset _).1 (map_one ρ ▸ om.image_mem_nhds (h1.and (ev B')))
      refine ⟨c, fun s hs => ?_⟩
      obtain ⟨d, ⟨⟨τ, o⟩, τ', o'⟩, rfl⟩ := hc s hs
      refine ⟨τ, τ', _, _, ⟨fun c => (o.1 c).trans (by simp only [map_mul, map_inv, hρ]; rfl), o.2⟩, ⟨fun c => by rw [hρ]; exact o'.1 c, o'.2⟩, fun v => ?_⟩
      rw [km, km, mul_inv_cancel_right]
  obtain ⟨θ, t1, t2⟩ := core e
  obtain ⟨η, u1, u2⟩ := core e⁻¹
  have t3 : ∀ d z, θ (T.af d z) = T.af (μ e d) (θ z) := fun d z => by
    rw [← t2, km]; simp
  have id1 := allEquivariantEmbeddingUnique_holds inQ p k Q a b Q hS hι T T ⊤ (Subgroup.subtype ⊤) ⟨θ.comp η, fun c => by
      show θ (η _) = _
      rw [u1, t1, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]⟩ (AlgHom.id _ _) hT isOpen_univ (by rw [Subgroup.range_subtype]; exact isOpen_univ)
    fun v z => ⟨by
      show θ (η _) = T.af v (θ (η z))
      rw [← t2, ← u2, km]; simp, rfl⟩
  exact ⟨RingEquiv.ofBijective θ ⟨θ.injective, fun y => ⟨η y, DFunLike.congr_fun id1 y⟩⟩, t1, t3, by simp⟩
theorem exists_openSubgroup_small_tower_lifts [Algebra.IsAlgebraic F k] (hS : IsOddProPSurfaceGroup p a b) (hι : Nonempty (k →+* PadicAlgCl p)) (T : BranchedGaloisCover k Q) (hT : T.IsFreeOnPlacesWithGenus g) (π : E →* (k ≃ₐ[F] k)) (μ : E →* MulAut Q) (pc : Continuous π)
    (cen : ∀ M : OpenSubgroup Q, ∀ᶠ e in 𝓝 1, ∀ q, (μ e q)⁻¹ * q ∈ M) (h : ∀ e, ∃ τ, T.LiesOverWithActionFixing (π e) τ (μ e) ∅) (B : Finset T.KK) :
    ∃ U : OpenSubgroup E, ∀ e ∈ U, ∃ τ, T.LiesOverWithActionFixing (π e) τ (μ e) B := by
  let U : Subgroup E :=
    { carrier := {e | ∃ τ, T.LiesOverWithActionFixing (π e) τ (μ e) B}
      one_mem' := ⟨1, by simp, by simp, by simp⟩
      mul_mem' := fun ⟨τ, o⟩ ⟨τ', o'⟩ => ⟨τ * τ', fun c => by rw [RingAut.mul_apply, o'.1, o.1, map_mul]; rfl,
        fun d z => by rw [RingAut.mul_apply, o'.2.1, o.2.1, map_mul]; rfl, fun z m => by rw [RingAut.mul_apply, o'.2.2 z m, o.2.2 z m]⟩
      inv_mem' := fun {e} ⟨τ, o⟩ => ⟨τ.symm, fun c => τ.symm_apply_eq.2 (by rw [o.1]; simp),
        fun d z => τ.symm_apply_eq.2 (by rw [o.2.1]; simp), fun z m => τ.symm_apply_eq.2 (o.2.2 z m).symm⟩ }
  refine ⟨⟨U, U.isOpen_of_mem_nhds (g := 1) ?_⟩, fun e m => m⟩
  have : ∀ z, ∀ᶠ e in 𝓝 (1 : E), ∀ τ, T.LiesOverWithActionFixing (π e) τ (μ e) ∅ → τ z = z := fun z => by
    obtain ⟨s, M, hs⟩ := tower_map_fixes_of_over_small hS hι T hT z
    have h1 : ∀ᶠ e in 𝓝 (1 : E), ∀ x ∈ s, π e x = x := (eventually_all_finset s).2 fun x _ =>
      ((stabilizer_isOpen_of_isIntegral (K := F) x).preimage pc).mem_nhds (by simp)
    filter_upwards [h1, cen M] with e u v τ using hs (π e).toRingEquiv _ τ u v
  filter_upwards [(eventually_all_finset B).2 fun z _ => this z] with e u
  obtain ⟨τ, o⟩ := h e
  exact ⟨τ, o.1, o.2.1, fun z m => u z m τ o⟩
end
theorem normalSubgroupDescentSubPadic_holds : NormalSubgroupDescentSubPadic := by
  classical
  intro p _ k Q _ _ _ _ _ _ _ _ _ hp hk F E _ _ _ _ _ _ _ _ j π κ sp ex L N i ρ 𝓘 sj hn hN sL hi hρ kp gm
  have ⟨jc, ji, pc, _, pk, hκ⟩ := ex
  have : CharZero F := (algebraMap F k).charZero
  have : IsAlgClosure F k := ⟨inferInstance, inferInstance⟩
  have : IsGalois F k := {}
  have : CompactSpace N := isCompact_iff_compactSpace.1 (hN ▸ (InfiniteGalois.fixingSubgroup_isClosed L).preimage pc : IsClosed (N : Set E)).isCompact
  replace hi : ∀ q, (i q : E) = j q := fun q => DFunLike.congr_fun hi q
  have su : Function.Surjective ρ := fun s => by
    obtain ⟨e, u⟩ := sj (s.restrictScalars F)
    exact ⟨⟨e, hN.ge ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x m => by rw [u]; exact s.commutes ⟨x, m⟩)⟩, AlgEquiv.ext fun x => by rw [hρ, u]; rfl⟩
  have ct : Continuous ρ := by
    refine continuous_of_continuousAt_one _ fun U hU => ?_
    rw [map_one, mem_nhds_one_galois_iff_exists_finset] at hU
    obtain ⟨S, hS⟩ := hU
    have : {t : k ≃ₐ[F] k | ∀ x ∈ S, t x = x} ∈ nhds (π (1 : N)) := by rw [OneMemClass.coe_one, map_one, mem_nhds_one_galois_iff_exists_finset]; exact ⟨S, fun _ h => h⟩
    exact Filter.mem_of_superset (f := 𝓝 (1 : N)) ((pc.comp continuous_subtype_val).continuousAt.preimage_mem_nhds this) fun e h => hS _ fun x m => (hρ e x).trans (h x m)
  have hκ' : ∀ (e : N) q, i (κ e q) = e * i q * e⁻¹ := fun e q => Subtype.ext (by simp [hi, hκ])
  obtain ⟨T, Φ, ty, rfl, -, sl, hΦ⟩ := gt_holds p k Q hp hk L N i ρ (κ.comp N.subtype) sL ⟨continuous_induced_rng.2 (jc.congr fun q => (hi q).symm),
    fun x y e => ji (by rw [← hi, ← hi, e]), ct, by rw [MonoidHom.range_eq_top.2 su]; exact isOpen_univ, SetLike.ext fun e => ⟨fun m => by
      obtain ⟨q, a⟩ := pk.le (show π e = 1 from AlgEquiv.ext fun x => (hρ e x).symm.trans (DFunLike.congr_fun m x))
      exact ⟨q, Subtype.ext ((hi q).trans a)⟩, by
      rintro ⟨q, rfl⟩
      exact AlgEquiv.ext fun x => by rw [hρ, hi, show π (j q) = 1 from pk.ge ⟨q, rfl⟩]; rfl⟩, hκ'⟩ 𝓘 gm
  have kc : ∀ e, Continuous (κ e) := fun e => by
    rw [(jc.isClosedEmbedding ji).isInducing.continuous_iff]
    simp only [Function.comp_def, hκ]
    fun_prop
  have km : ∀ a b x, κ a (κ b x) = κ (a * b) x := fun a b x => by rw [map_mul]; rfl
  obtain ⟨T', Ψ, t1, t2, t3, t4⟩ := levelsBind_of_towerHasLevels (curveTower_CM fx_holds₂ gs_holds₂) (gu_of_rk curveTower_RK) (lv_of_f0 curveTower_F0) (xt_of_hm hm_holds) curveTower_LM p k Q hp hk F E j π κ sp ex {p} k T hk ty kp fun l ko => by
    obtain ⟨T1, i1, qu, fu⟩ := (lv_of_f0 curveTower_F0 p k Q hp hk _ T ty).2 l
    have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
    let φ (e : E) : l.O.toSubgroup →* l.O.toSubgroup := ((κ e : Q →* Q).comp l.O.toSubgroup.subtype).codRestrict _ fun v => ko _ _ v.2
    have fc : ∀ e, Continuous (φ e) := fun e => ((kc _).comp continuous_subtype_val).subtype_mk _
    have fm : ∀ e e' v, φ e (φ e' v) = φ (e * e') v := fun e e' v => Subtype.ext (km _ _ _)
    have f1 : ∀ v, φ 1 v = v := fun v => Subtype.ext (show κ 1 v.1 = v by simp)
    have fs : ∀ e, Function.Surjective (φ e) := fun e v => ⟨φ e⁻¹ v, by rw [fm, mul_inv_cancel, f1]⟩
    have k0 : ∀ e v, v ∈ l.q.ker → φ e v ∈ l.q.ker := fun e v m => l.ker ▸ klA (φ e) (fc e) (fun x hx => kp _ _ hx) (l.ker ▸ m)
    have kk : ∀ e v, φ e v ∈ l.q.ker ↔ v ∈ l.q.ker := fun e v => ⟨fun m => by have := k0 e⁻¹ _ m; rwa [fm, inv_mul_cancel, f1] at this, k0 e v⟩
    choose μ0 h0 using fun e => exists_mulAut_descend_of_ker_iff l.q l.sur (φ e) (fs e) (kk e)
    let μ : E →* MulAut l.Y.Q := .mk' μ0 fun e e' => MulEquiv.ext (l.sur.forall.2 fun v => by rw [MulAut.mul_apply, h0, h0, h0, fm])
    have hμ : ∀ e v, μ e (l.q v) = l.q (φ e v) := h0
    have mc : ∀ e, Continuous (μ e) := fun e => (l.con.isClosedMap.isQuotientMap l.con l.sur).continuous_iff.2 ((l.con.comp (fc e)).congr fun v => (hμ e v).symm)
    refine ⟨T1, fu, fun B => ?_⟩
    obtain ⟨U, hU⟩ := exists_openSubgroup_small_tower_lifts (sg_tp_generators l.Y) hk T1 fu π μ pc (fun M => by
        filter_upwards [act_cen j κ jc ji hκ ((M.toSubgroup.comap l.q).map l.O.toSubgroup.subtype) (l.O.isOpen.isOpenMap_subtype_val _ (M.isOpen.preimage l.con))] with e u
        refine l.sur.forall.2 fun v => ?_
        obtain ⟨w, a, b⟩ := u v
        rw [hμ, ← map_inv, ← map_mul, show (φ e v)⁻¹ * v = w from Subtype.ext b.symm]
        exact a)
      (exists_tower_lift (sg_tp_generators l.Y) hk sL T1 fu π μ mc N hn ρ su ct hρ fun B => by
        filter_upwards [(eventually_all_finset (B.image i1)).2 fun z _ => (sl.2 z).mem_nhds (show Φ 1 z = z by simp)] with n u
        exact exists_ov_on_quotient_tower l.sur qu (τ := Φ n) (κ := κ n) ⟨fun c => by rw [sl.1, hρ], fun d z => by
          rw [← hΦ, MonoidHom.comp_apply, MonoidHom.comp_apply, hκ', ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel_right], u⟩
          (φ n) (fun _ => rfl) (fs n) (kk n) (hμ n) B fun z m => Finset.mem_image_of_mem _ m) B
    exact ⟨U, fun e m => (hU e m).imp fun τ o => ⟨μ e, o, fun u v w => by rw [hμ, show v = φ e u from Subtype.ext w]⟩⟩
  exact t2 ▸ curveTower_FN curveTower_F0 p k Q hp hk F E j π κ sp ex sj {p} T' Ψ t1 t3 t4
end ProPGrothendieck.MarkedSurfaceGroups
