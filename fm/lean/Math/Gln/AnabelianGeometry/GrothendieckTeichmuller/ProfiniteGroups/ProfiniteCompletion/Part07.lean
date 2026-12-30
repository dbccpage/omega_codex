import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part05
noncomputable section
open Filter Topology Set
namespace PadicSections.GrothendieckTeichmullerTheory.T

theorem discreteCovering_of_pathClassGroup_basics (hUBas : UBas) : UniquePathLifting := by
  rintro X Y _ _ p cov y x' _ ⟨γ, rfl⟩
  let Γ := cov.liftPath γ.toContinuousMap y γ.source
  have h1 := cov.liftPath_lifts γ.toContinuousMap y γ.source
  let Γ' : Path y (Γ 1) := ⟨Γ, cov.liftPath_zero .., rfl⟩
  refine ⟨(Γ 1, discretePathClass Γ'), ⟨(congrFun h1 1).trans γ.target, ⟨_, rfl⟩, ?_⟩, ?_⟩
  · rw [discretePathMap_discretePathClass₂]; exact discretePathClass_congr₃ _ _ (congrFun h1)
  · rintro ⟨y', g⟩ ⟨h0, h, e⟩
    dsimp only at h0 h e
    obtain ⟨δ, rfl⟩ := h
    subst h0
    rw [discretePathMap_discretePathClass₂] at e
    have H : δ.toContinuousMap.HomotopicRel Γ {0, 1} :=
      (cov.homotopicRel_iff_comp ⟨0, by simp, δ.source.trans Γ'.source.symm⟩).2 (by
        rw [show ContinuousMap.comp ⟨p, cov.continuous⟩ Γ = γ.toContinuousMap from
          ContinuousMap.ext (congrFun h1)]
        exact (hUBas X).2.1 _ _ _ _ e)
    have e1 : Γ 1 = y' := (H.fst_eq_snd (x := 1) (by simp)).symm.trans δ.target
    exact Prod.ext e1.symm ((ucls_eq_of_homotopic (p := δ) (q := ⟨Γ, Γ'.source, e1⟩) H).trans (discretePathClass_congr₃ _ _ fun _ => rfl))

theorem coverQuotient_of_premises (_ : UBas) (hCovD : UniquePathLifting) : QuotientCoveringDeckCharacter := by
  intro X Y Γ _ _ _ _ p hq s hs
  have := hq.isCancelSMul
  let Lf : PathGroupoidUniversalGroup X → Y → Y → Prop := fun g y y' => ∃ h ∈ DiscretePathClasses y y', umap p h = g
  have sm : ∀ (c : Γ) g y y', Lf g y y' → Lf g (c • y) (c • y') := by
    rintro c _ y y' ⟨h, a, rfl⟩
    let m : C(Y, Y) := ⟨fun y => c • y, hq.continuous_const_smul c⟩
    refine ⟨_, umap_mem_ud m a, ?_⟩
    rw [← discretePathMap_comp₂, show p.comp m = p from ContinuousMap.ext fun y => hq.map_smul c]
  have uq : ∀ g y z (c c' : Γ), Lf g y (c • z) → Lf g y (c' • z) → c = c' := by
    rintro _ y z c c' ⟨h, a, rfl⟩ ⟨h', a', e⟩
    have := (hCovD X Y p hq.isCoveringMap y _ _ (umap_mem_ud p a)).unique (y₁ := (_, h)) (y₂ := (_, h'))
      ⟨rfl, a, rfl⟩ ⟨(hq.map_smul c').trans (hq.map_smul c).symm, a', e⟩
    exact IsCancelSMul.right_cancel _ _ z (congrArg Prod.fst this)
  have ex : ∀ x x' (γ : Path x x'), ∃ c : Γ, Lf (discretePathClass γ) (s x) (c • s x') := fun x x' γ => by
    obtain ⟨⟨y', h⟩, ⟨a, b, e⟩, -⟩ := hCovD X Y p hq.isCoveringMap (s x) x' (discretePathClass γ)
      (by rw [hs]; exact ⟨γ, rfl⟩)
    obtain ⟨c, rfl⟩ := hq.apply_eq_iff_mem_orbit.1 (a.trans (hs x').symm)
    exact ⟨c, h, b, e⟩
  choose c hc using ex
  refine ⟨PathGroupoidUniversalGroup.lift (fun x x' γ => (c x x' γ)⁻¹) (fun x y z γ δ => ?_) fun x y γ δ H => ?_, ?_⟩
  · rw [← mul_inv_rev, inv_inj]
    refine uq _ _ _ _ _ (hc _ _ _) ?_
    obtain ⟨h, a, e⟩ := hc _ _ γ
    obtain ⟨h', a', e'⟩ := sm (c _ _ γ) _ _ _ (hc _ _ δ)
    exact ⟨_, by rw [mul_smul]; exact mul_mem_discretePathClasses₃ a' a, by rw [map_mul, e, e', ucls_path_trans]⟩
  · rw [uq _ _ _ _ _ (hc _ _ γ) (ucls_eq_of_homotopic H ▸ hc _ _ δ)]
  · rintro y y' g g' e e' _ ⟨h, rfl⟩
    rw [discretePathMap_discretePathClass₂, PathGroupoidUniversalGroup.lift_apply_ucls, inv_eq_iff_eq_inv, mul_inv_rev, inv_inv]
    refine uq _ _ _ _ _ (hc _ _ _) ?_
    have := sm g⁻¹ _ _ _ ⟨_, ⟨h, rfl⟩, discretePathMap_discretePathClass₂ p h⟩
    rwa [mul_smul, ← e', ← inv_smul_eq_iff.2 e]

theorem exists_path_range_subset_of_isPathConnected {X : Type} [TopologicalSpace X] {V : Set X} (h : IsPathConnected V) {x y : X}
    (hx : x ∈ V) (hy : y ∈ V) : ∃ p : Path x y, range p ⊆ V := by
  obtain ⟨p, hp⟩ := h.joinedIn x hx y hy
  exact ⟨p, range_subset_iff.2 hp⟩

theorem exists_potential_of_kil {X H : Type} [TopologicalSpace X] [Group H] (k : PathGroupoidUniversalGroup X →* H) {V : Set X}
    (h : IsPathConnected V) (hk : KillsLoopsIn k V) {b : X} (hb : b ∈ V) : ∃ κ : X → H, κ b = 1 ∧
      ∀ x y (δ : Path x y), range δ ⊆ V → κ y = k (discretePathClass δ) * κ x := by
  classical
  choose p hp using fun (x : X) (hx : x ∈ V) => exists_path_range_subset_of_isPathConnected h hb hx
  refine ⟨fun x => if hx : x ∈ V then k (discretePathClass (p x hx)) else 1, (dif_pos hb).trans (hk _ _ (hp b hb)),
    fun x y δ hδ => ?_⟩
  have hx := hδ ⟨0, δ.source⟩
  have hy := hδ ⟨1, δ.target⟩
  simp only [dif_pos hx, dif_pos hy]
  rw [← map_mul, ← ucls_path_trans]
  exact map_ucls_eq_of_kil_of_range_subset hk _ _ (hp y hy) (by rw [Path.trans_range]; exact union_subset (hp x hx) hδ)

theorem coverExists_of_premises (hHolCov : HolCov) (hHolOf : HolOf) (hHol : Hol) : CovEx := by
  rintro X F _ k ⟨lp, hn⟩
  have h0 : ∀ p : X, ∃ V ∈ 𝓝 p, ∃ κ : X → Equiv.Perm F, κ p = 1 ∧
      ∀ x y (δ : Path x y), range δ ⊆ V → κ y = k (discretePathClass δ) * κ x := fun p => by
    obtain ⟨V, a, b⟩ := hn p
    obtain ⟨U, ⟨c, d⟩, e⟩ := (path_connected_basis p).mem_iff.1 a
    exact ⟨U, c, exists_potential_of_kil k d (fun x γ h => by
      rw [show discretePathClass γ = 1 from b x γ (h.trans e), map_one]) (mem_of_mem_nhds c)⟩
  choose V hV φ h1 h2 using h0
  have co : Coc φ := fun p => by
    filter_upwards [eventually_mem_nhds_iff.2 (hV p)] with q hq
    obtain ⟨U, ⟨c, d⟩, e⟩ := (path_connected_basis q).mem_iff.1 (inter_mem hq (hV q))
    filter_upwards [c] with r hr
    obtain ⟨δ, hδ⟩ := exists_path_range_subset_of_isPathConnected d (mem_of_mem_nhds c) hr
    rw [h2 p q r δ (hδ.trans (e.trans inter_subset_left)), h2 q q r δ (hδ.trans (e.trans inter_subset_right)),
      h1, mul_one]
  obtain ⟨cov, hc⟩ := hHolCov X _ F φ co
  refine ⟨X × F, covT φ F, @ContinuousMap.mk _ _ (covT φ F) _ Prod.fst (@IsCoveringMap.continuous _ _ (covT φ F) _ _ cov),
    Prod.snd, cov, Function.bijective_id, ?_⟩
  letI := covT φ F
  rintro y y' _ ⟨h, rfl⟩
  obtain ⟨⟨ψ, hψ⟩, h3⟩ := hHol X _ φ co _ _ (h.map cov.continuous)
  have h4 := (hc _ (fun s => (h s).1) (fun s => (h s).2) (cov.continuous.comp h.continuous)).1 h.continuous
  have h5 := apply_one_eq_apply_zero_of_eventually_eq (fun s => (ψ s)⁻¹ • (h s).2) fun t => by
    filter_upwards [hψ t, h4 t] with s a b
    rw [a, b, mul_inv_rev, mul_smul]
    exact congrArg _ (inv_smul_smul _ _)
  rw [discretePathMap_discretePathClass₂, hHolOf X _ _ φ _ k (MonoidHom.id _) (fun _ => 1) (hHol X _ φ co)
    (fun p => ⟨_, hV p, fun q γ e => by simp [h2 p p q γ e, h1]⟩) _ _ _ ⟨_, rfl⟩]
  simp only [h.source, h.target] at h5
  rw [one_mul, inv_one, mul_one, MonoidHom.id_apply]
  refine (congrArg (· • y.2) (h3 ψ hψ)).trans ?_
  simp only [mul_smul, ← h5, smul_inv_smul]

theorem exists_nhds_isPathConnected_preimage_of_fat {X : Type} [TopologicalSpace X] {W : Set X} (h : IsLocallyNonseparatingDenseOpen W) (p : X) {U : Set X} (hU : U ∈ 𝓝 p) :
    ∃ V ∈ 𝓝 p, V ⊆ U ∧ IsPathConnected (Subtype.val ⁻¹' V : Set W) := by
  obtain ⟨V, a, b, c⟩ := h.2 p U hU
  refine ⟨V, a, b, ?_⟩
  have := c.preimage_coe inter_subset_right
  rwa [preimage_inter, Subtype.coe_preimage_self, inter_univ] at this

theorem fillExtension_of_premises (hHol : Hol) (hHolOf : HolOf) : FillExt := by
  intro X H _ _ W k fat hk
  have h0 : ∀ p : X, ∃ V ∈ 𝓝 p, ∃ κ : W → H, (∀ h : p ∈ W, κ ⟨p, h⟩ = 1) ∧
      ∀ x y (δ : Path x y), range δ ⊆ Subtype.val ⁻¹' V → κ y = k (discretePathClass δ) * κ x := fun p => by
    obtain ⟨U, a, b⟩ := hk p
    obtain ⟨V, c, d, e⟩ := exists_nhds_isPathConnected_preimage_of_fat fat p a
    have kl : KillsLoopsIn k (Subtype.val ⁻¹' V) := fun x γ h => b x γ (h.trans (preimage_mono d))
    by_cases h : p ∈ W
    · obtain ⟨κ, f, g⟩ := exists_potential_of_kil k e kl (b := ⟨p, h⟩) (mem_of_mem_nhds c :)
      exact ⟨V, c, κ, fun _ => f, g⟩
    · obtain ⟨κ, -, g⟩ := exists_potential_of_kil k e kl e.nonempty.some_mem
      exact ⟨V, c, κ, fun j => (h j).elim, g⟩
  choose V hV κ h1 h2 using h0
  let R : X → X → H → Prop := fun p q c => ∀ᶠ r in 𝓝 q, ∀ h : r ∈ W, κ p ⟨r, h⟩ = κ q ⟨r, h⟩ * c
  let φ : X → X → H := fun p q => Classical.epsilon (R p q)
  have hR : ∀ p q, V p ∈ 𝓝 q → R p q (φ p q) := fun p q h => Classical.epsilon_spec (p := R p q) (by
    obtain ⟨U, a, b, c⟩ := exists_nhds_isPathConnected_preimage_of_fat fat q (inter_mem h (hV q))
    obtain ⟨w, hw⟩ := c.nonempty
    refine ⟨(κ q w)⁻¹ * κ p w, mem_of_superset a fun r hr h => ?_⟩
    obtain ⟨δ, hδ⟩ := exists_path_range_subset_of_isPathConnected c hw (y := ⟨r, h⟩) hr
    rw [h2 p _ _ δ (hδ.trans (preimage_mono (b.trans inter_subset_left))),
      h2 q _ _ δ (hδ.trans (preimage_mono (b.trans inter_subset_right)))]
    group)
  have co : Coc φ := fun p => by
    filter_upwards [eventually_mem_nhds_iff.2 (hV p)] with q hq
    filter_upwards [eventually_mem_nhds_iff.2 hq, eventually_mem_nhds_iff.2 (hV q),
      (hR p q hq).eventually_nhds] with r a b c
    obtain ⟨U, -, d, e⟩ := exists_nhds_isPathConnected_preimage_of_fat fat r (c.and ((hR p r a).and (hR q r b)))
    obtain ⟨w, hw⟩ := e.nonempty
    obtain ⟨e1, e2, e3⟩ := d hw
    refine mul_left_cancel (a := κ r w) ?_
    rw [← mul_assoc]
    exact (e2 w.2).symm.trans ((e1 w.2).trans (congrArg (· * _) (e3 w.2)))
  refine ⟨hol φ, monoidHom_ext_discretePathClass fun x y γ => ?_⟩
  rw [hHolOf W H H (fun p q => φ p q) ((hol φ).comp (umap (sv W))) k (MonoidHom.id _) (fun _ => 1)
    (fun x y γ => by
      rw [MonoidHom.comp_apply, discretePathMap_discretePathClass₂]; exact hHol X H φ co _ _ (γ.map (sv W).continuous))
    (fun p => ⟨Subtype.val ⁻¹' interior (V p), continuous_subtype_val.continuousAt.preimage_mem_nhds
      (interior_mem_nhds.2 (hV p)), fun q δ e => ?_⟩) x y _ ⟨γ, rfl⟩]
  · simp
  · have a := (hR p q (mem_interior_iff_mem_nhds.1 (e ⟨1, δ.target⟩))).self_of_nhds q.2
    have b := h2 p p q δ (e.trans (preimage_mono interior_subset))
    rw [h1 q q.2, one_mul] at a
    rw [h1 p p.2, mul_one] at b
    simp [← a, ← b]

theorem fillingOnto_of_initial (ini_holds : Ini) : FillOn := by
  rintro X _ W ⟨lp, hn⟩ fat x y
  suffices h : SurjOn (umap (sv W)) (DiscretePathClasses x y) (DiscretePathClasses x.1 y.1) by
    refine ⟨h, ?_⟩
    rw [SurjOn, P_eq_closure_image_discretePathClasses, P_eq_closure_image_discretePathClasses]
    exact (closure_mono (image_mono h)).trans (hat_map_image_closure_of_image _ _).ge
  rintro _ ⟨γ, rfl⟩
  obtain ⟨κ, k0, k1, hκ⟩ := ini_holds X _ _ γ
  let gd : unitInterval → Prop := fun t => ∃ V ∈ 𝓝 (γ t), ∀ (w : W) (δ : Path (γ t) w), range δ ⊆ V →
    discretePathClass δ * κ t ∈ umap (sv W) '' DiscretePathClasses x w
  have lc := apply_one_eq_apply_zero_of_eventually_eq gd fun t => by
    obtain ⟨V0, a, kl⟩ := hn (γ t)
    obtain ⟨V, b, c, d⟩ := exists_nhds_isPathConnected_preimage_of_fat fat _ a
    have step : ∀ s s' (ε : Path (γ s) (γ s')), V ∈ 𝓝 (γ s) → V ∈ 𝓝 (γ s') → range ε ⊆ V0 →
        κ s' = discretePathClass ε * κ s → gd s → gd s' := by
      rintro s s' ε h1 h2 h3 h4 ⟨V', h5, h6⟩
      obtain ⟨U, ⟨u1, u2⟩, u3⟩ := (path_connected_basis (γ s)).mem_iff.1 (inter_mem h5 h1)
      obtain ⟨U', -, u4, u5⟩ := exists_nhds_isPathConnected_preimage_of_fat fat _ u1
      obtain ⟨w, hw⟩ := u5.nonempty
      obtain ⟨δ, hδ⟩ := exists_path_range_subset_of_isPathConnected u2 (mem_of_mem_nhds u1) (u4 hw)
      obtain ⟨g, g1, g2⟩ := h6 w δ (hδ.trans (u3.trans inter_subset_left))
      refine ⟨V, h2, fun w' δ' h7 => ?_⟩
      obtain ⟨η, hη⟩ := exists_path_range_subset_of_isPathConnected d (x := w) (y := w') (u3 (u4 hw)).2 (h7 ⟨1, δ'.target⟩)
      refine ⟨_, mul_mem_discretePathClasses₃ ⟨η, rfl⟩ g1, ?_⟩
      have := map_ucls_eq_of_kil_of_range_subset kl (δ.trans (η.map (sv W).continuous)) (ε.trans δ')
        (by rw [Path.trans_range]
            exact union_subset (hδ.trans (u3.trans (inter_subset_right.trans c)))
              (range_subset_iff.2 fun r => c (hη ⟨r, rfl⟩)))
        (by rw [Path.trans_range]; exact union_subset h3 (h7.trans c))
      rw [map_mul, g2, h4, discretePathMap_discretePathClass₂, ← mul_assoc, ← mul_assoc]
      exact congrArg (· * κ s) ((ucls_path_trans _ _).symm.trans (this.trans (ucls_path_trans _ _)))
    filter_upwards [(hκ t).2 V0 a, γ.continuous.continuousAt.eventually (eventually_mem_nhds_iff.2 b)]
      with s ⟨ε, e1, e2⟩ e3
    exact propext ⟨step s t ε.symm e3 b (by rwa [Path.symm_range]) (by rw [discretePathClass_symm₃, e2]; group),
      step t s ε b e3 e1 e2⟩
  obtain ⟨V, a, b⟩ : gd 1 := lc ▸ ⟨W, fat.1.mem_nhds (γ.source.symm ▸ x.2), fun w δ h =>
    ⟨_, ⟨pathInSubset (δ.cast γ.source.symm rfl) h, rfl⟩, by
      rw [k0, mul_one]; exact (umap_sv_ucls _ _).trans (discretePathClass_congr₃ _ _ fun _ => rfl)⟩⟩
  have := b y ((Path.refl _).cast rfl γ.target.symm) (range_subset_iff.2 fun _ => mem_of_mem_nhds a)
  rwa [discretePathClass_congr₃ (Path.cast _ _ _) (Path.refl (γ 1)) fun _ => rfl, discretePathClass_refl₄, one_mul, k1] at this

theorem fillKernel_of_premises (hFillExt : FillExt) (hFillOn : FillOn) (hKerCl : KerCl) (hPiHat : PiHat)
    (hUBas : UBas) : FillKer := by
  intro X _ W nX nW fat x N hN hl g hg e
  obtain ⟨r, t, t0, hr⟩ := (hUBas W).2.2 x
  let N1 := (N.comap (Hat.of.comp (DiscreteFundamentalGroup x).subtype)).normalCore
  obtain ⟨k', hk⟩ := hFillExt X _ W ((QuotientGroup.mk' N1).comp r) fat fun p => by
    by_cases h : p ∈ W
    · obtain ⟨V, a, b⟩ := nW.2 ⟨p, h⟩
      refine ⟨_, fat.1.isOpenMap_subtype_val.image_mem_nhds a, fun w γ c => ?_⟩
      rw [preimage_image_eq _ Subtype.val_injective] at c
      rw [show discretePathClass γ = 1 from b w γ c, map_one]
    · obtain ⟨V, a, b⟩ := hl p h
      refine ⟨V, a, fun w γ c => ?_⟩
      by_cases j : Joined x w
      · refine (QuotientGroup.eq_one_iff _).2 fun z => ?_
        obtain ⟨d, e⟩ := (hr w w _ ⟨γ, rfl⟩).1 j
        obtain ⟨q, hq⟩ := mul_mem_discretePathClasses₃ d (inv_mem_discretePathClasses₃ (mem_ui_iff_mem_ud.1 z.2))
        have := b w γ q c
        rw [cls, cls, hq, ← map_inv, ← map_mul, ← map_mul] at this
        show Hat.of (z.1 * (r (discretePathClass γ)).1 * z.1⁻¹) ∈ N
        rw [e]; convert this using 2; group
      · rw [MonoidHom.comp_apply, (hr w w _ ⟨γ, rfl⟩).2 j, map_one]
  have im : (DiscreteFundamentalGroup x).map (umap (sv W)) = DiscreteFundamentalGroup x.1 := le_antisymm
    (by rintro _ ⟨u, a, rfl⟩; exact mem_ui_iff_mem_ud.2 (umap_mem_ud (sv W) (mem_ui_iff_mem_ud.1 a))) fun u a => by
      obtain ⟨v, b, c⟩ := (hFillOn X W nX fat x x).1 (mem_ui_iff_mem_ud.1 a)
      exact ⟨v, mem_ui_iff_mem_ud.2 b, c⟩
  refine closure_minimal ?_ hN (((hKerCl W _ (umap (sv W)) x).2 (im ▸ (hPiHat X x.1).1)).le ⟨hg, e⟩)
  rintro _ ⟨u, ⟨a, b⟩, rfl⟩
  have h1 := DFunLike.congr_fun hk u
  rw [MonoidHom.comp_apply, b, map_one] at h1
  have h2 : Hat.of (r u).1 ∈ N := 
    (N.comap (Hat.of.comp (DiscreteFundamentalGroup x).subtype)).normalCore_le ((QuotientGroup.eq_one_iff (r u)).1 h1.symm)
  rwa [((hr x x u a).1 (Joined.refl x)).2, t0, inv_one, one_mul, mul_one] at h2

end PadicSections.GrothendieckTeichmullerTheory.T
