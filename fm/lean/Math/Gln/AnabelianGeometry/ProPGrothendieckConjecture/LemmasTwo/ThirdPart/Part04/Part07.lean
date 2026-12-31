import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part04.Statements

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.I
open Function Filter Topology Set Complex
theorem smul_eq_self_of_preconnected_closure {G Y B : Type} [Group G] [TopologicalSpace G] [MeasureValuedCocycles.Pf G] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [TopologicalSpace B] [T2Space B] [MulAction G Y] [ContinuousSMul G Y] {π : Y → B} (c : Continuous π)
    (o : ∀ y y', π y = π y' ↔ ∃ g : G, g • y = y') (g : G) (z : Y) (h : ∀ O ∈ 𝓝 (π z), ∃ E ⊆ π ⁻¹' O, IsPreconnected E ∧ z ∈ closure E ∧ g • z ∈ closure E) : g • z = z := by_contra fun n => by
  have cz : Continuous fun k : G => k • z := by fun_prop
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_ne_fun cz (continuous_const (y := g • z))) (by simpa using Ne.symm n)
  have op : IsOpen {k : G | k • z ∈ (· • z) '' (N : Set G)} := isOpen_iff_mem_nhds.2 fun k ⟨a, b, e⟩ => mem_of_superset ((N.isOpen.preimage (continuous_mul_const k⁻¹)).mem_nhds (by simp)) fun x m => ⟨_, mul_mem m b, by simp [mul_smul, e]⟩
  obtain ⟨A, A', a, a', s, s', d⟩ := SeparatedNhds.of_isCompact_isCompact (N.isClosed.isCompact.image cz) (op.isClosed_compl.isCompact.image cz) (disjoint_left.2 fun _ a ⟨_, b, e⟩ => b (e ▸ a :))
  obtain ⟨E, e1, e2, e3, e4⟩ := h _ ((c.isClosedMap _ (a.union a').isClosed_compl).isOpen_compl.mem_nhds fun ⟨y, m, e⟩ => let ⟨k, e⟩ := (o ..).1 e.symm; m (e ▸ (em _).imp (@s _) fun b => s' ⟨k, b, rfl⟩))
  obtain e | e := e2.subset_or_subset a a' d fun y m => by_contra fun k => e1 m ⟨y, k, rfl⟩
  exacts [(d.mono_left e).closure_left a' |>.notMem_of_mem_left e4 (s' ⟨g, fun ⟨_, b, e⟩ => hN b e, rfl⟩), (d.symm.mono_left e).closure_left a |>.notMem_of_mem_left e3 (s ⟨1, one_mem _, one_smul ..⟩)]
theorem lp_of (li : LiftsExist₂) : OneLoopForEachPoint := by
  intro G Y B _ _ _ _ _ _ _ _ _ _ π U c su ob fr i S oe hU y
  classical
  replace li := li G Y B π U c su ob fr
  subst hU
  obtain ⟨x, xS, hx⟩ | hy := em (π y ∈ i '' (S : Set ℂ)ᶜ)
  swap
  · exact ⟨1, fun a => (su _).imp fun _ h => ⟨h, one_smul ..⟩, fun h j => (hy j.source_mem).elim⟩
  have πg : ∀ (g : G) y, π (g • y) = π y := fun g y => ((ob ..).2 ⟨g, rfl⟩).symm
  have df : ∀ {X : Type} [TopologicalSpace X] {A : Set X} {f f' : X → Y}, IsPreconnected A → ContinuousOn f A → ContinuousOn f' A → (∀ a ∈ A, ∃ z ∉ S, π (f a) = i z ∧ π (f' a) = i z) → ∃ g : G, ∀ a ∈ A, g • f a = f' a := fun a b d e =>
    have := Subtype.preconnectedSpace a; ((li _).1 _ _ b.domRestrict d.domRestrict (funext fun a => let ⟨_, _, s, t⟩ := e _ a.2; s.trans t.symm) fun a => let ⟨_, r, s, _⟩ := e _ a.2; ⟨_, r, s.symm⟩).imp fun _ => Subtype.forall.1
  have se : ∀ V : Set ℂ, IsOpen V → (V.Nonempty → ContractibleSpace V) → (∀ z ∈ V, z ∉ S) → ∃ s : ℂ → Y, ContinuousOn s V ∧ ∀ z ∈ V, π (s z) = i z := fun V o k m => V.eq_empty_or_nonempty.elim (fun e => ⟨fun _ => y, by simp [e]⟩) fun n => by
    have := k n
    have := o.locallyPathConnectedSpace
    obtain ⟨s, s1, s2⟩ := (li V).2 (i ∘ Subtype.val) (oe.continuous.comp continuous_subtype_val) fun a => ⟨a, m a a.2, rfl⟩
    exact ⟨Subtype.val.extend s fun _ => y, continuousOn_iff_continuous_domRestrict.2 (s1.congr fun a => (Subtype.val_injective.extend_apply ..).symm), fun z o => (congrArg π (Subtype.val_injective.extend_apply _ _ ⟨z, o⟩)).trans (congrFun s2 _)⟩
  obtain ⟨b, hb⟩ := (dense_biInter_of_isOpen (f := fun a : ℂ × ℂ => {b | ((a.1 - b) / (a.1 - a.2)).im ≠ 0}) (fun a _ => isOpen_ne_fun (by fun_prop) continuous_const) (insert x S).offDiag.countable_toSet fun a m =>
    (dense_compl_singleton 0).preimage (isOpenMap_im.comp ((Homeomorph.subLeft a.1).trans (.mulRight₀ _ (inv_ne_zero (sub_ne_zero.2 (Finset.mem_offDiag.1 m).2.2)))).isOpenMap)).nonempty
  obtain ⟨u, hu⟩ : ∃ u : ℂ → ℂ →ᵃ[ℝ] ℂ, ∀ a z, u a z = (a - z) / (a - b) := ⟨fun a => .const ℝ ℂ (a / (a - b)) - (LinearMap.mulRight ℝ (a - b)⁻¹).toAffineMap, fun a z => by simp; ring⟩
  replace hb : ∀ a ∈ S, ∀ z ∈ insert x S, a ≠ z → (u a z).im ≠ 0 := fun a m z m' n o => mem_iInter₂.1 hb (a, z) (Finset.mem_offDiag.2 ⟨by simp [m], m', n⟩) (by rw [← inv_div, ← hu, inv_im, o]; simp)
  have hx' := fun a m => hb a m x (by simp) fun e => xS (e ▸ m)
  have b0 : ∀ a ∈ S, a - b ≠ 0 := fun a m e => by simpa [hu, e] using hx' a m
  have uc := fun a => (u a).continuous_of_finiteDimensional
  obtain ⟨V, hV⟩ : ∃ V, V = ⋂ a ∈ S, u a ⁻¹' slitPlane := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℂ → Set ℂ, ∀ a, C a = ⋂ a' ∈ S.erase a, u a' ⁻¹' {w | 0 < w.im * (u a' a).im} := ⟨_, fun _ => rfl⟩
  have mV : ∀ z, z ∈ V ↔ ∀ a ∈ S, 0 < (u a z).re ∨ (u a z).im ≠ 0 := by simp [hV, mem_slitPlane_iff]
  have mC : ∀ a z, z ∈ C a ↔ ∀ a' ≠ a, a' ∈ S → 0 < (u a' z).im * (u a' a).im := by simp [hC]
  have Vo : IsOpen V := hV ▸ isOpen_biInter_finset fun a _ => isOpen_slitPlane.preimage (uc a)
  have Co : ∀ a, IsOpen (C a) := fun a => hC a ▸ isOpen_biInter_finset fun a _ => (isOpen_lt continuous_const (by fun_prop)).preimage (uc a)
  have VS : ∀ z ∈ V, z ∉ S := fun z o m => by simpa [hu] using (mV z).1 o z m
  have CV : ∀ a, ∀ z ∈ C a, u a z ∈ slitPlane → z ∈ V := fun a z o m => (mV z).2 fun a' k => (eq_or_ne a' a).elim (· ▸ m) fun n => .inr (left_ne_zero_of_mul ((mC a z).1 o a' n k).ne')
  let W := fun a => C a ∩ u a ⁻¹' {w | w.re < 0}
  have Wo : ∀ a, IsOpen (W a) := fun a => (Co a).inter ((isOpen_lt continuous_re continuous_const).preimage (uc a))
  have Wc : ∀ a, Convex ℝ (W a) := fun a => .inter (hC a ▸ convex_iInter₂ fun _ _ => (convex_halfSpace_gt ⟨by simp [add_mul], by simp [mul_assoc]⟩ 0).affine_preimage _) ((convex_halfSpace_re_lt 0).affine_preimage _)
  have WS : ∀ a, ∀ z ∈ W a, z ∉ S := fun a z o m => (eq_or_ne z a).elim (fun e => by simpa [hu, e] using o.2) fun n => by simpa [hu] using (mC a z).1 o.1 z n m
  obtain ⟨s, s1, s2, rfl⟩ : ∃ s : ℂ → Y, ContinuousOn s V ∧ (∀ z ∈ V, π (s z) = i z) ∧ s x = y := by
    obtain ⟨s, s1, s2⟩ := se V Vo (StarConvex.contractibleSpace (x := b) (hV ▸ starConvex_iInter₂ fun a m => .affine_preimage _ (by rw [hu, div_self (b0 a m)]; exact starConvex_one_slitPlane))) VS
    obtain ⟨g, e⟩ := (ob ..).1 ((s2 x ((mV x).2 fun a m => .inr (hx' a m))).trans hx)
    exact ⟨_, s1.const_smul g, by simpa only [Pi.smul_apply, πg], e⟩
  have dg : ∀ a (t : ℂ → Y) (A : Set ℂ), ContinuousOn t (W a) → (∀ z ∈ W a, π (t z) = i z) → Convex ℝ A → A ⊆ slitPlane → ∃ g : G, ∀ z ∈ W a ∩ u a ⁻¹' A, g • s z = t z := fun a t A t1 t2 k l =>
    df ((Wc a).inter (k.affine_preimage _)).isPreconnected (s1.mono fun z o => CV a z o.1.1 (l o.2)) (t1.mono inter_subset_left) fun z o => ⟨z, WS a z o.1, s2 z (CV a z o.1.1 (l o.2)), t2 z o.1⟩
  choose t t1 t2 t3 using fun a => show ∃ t : ℂ → Y, ContinuousOn t (W a) ∧ (∀ z ∈ W a, π (t z) = i z) ∧ ∀ z ∈ W a, 0 < (u a z).im → s z = t z from
    let ⟨t, t1, t2⟩ := se _ (Wo a) (Wc a).contractibleSpace (WS a); let ⟨g, e⟩ := dg a t _ t1 t2 (convex_halfSpace_im_gt 0) fun _ o => .inr o.ne'; ⟨_, t1.const_smul g⁻¹, by simpa only [Pi.smul_apply, πg], fun z o m => eq_inv_smul_iff.2 (e z ⟨o, m⟩)⟩
  choose g hg using fun a => dg a _ _ (t1 a) (t2 a) (convex_halfSpace_im_lt 0) fun _ o => .inr o.ne
  refine ⟨fun a => g a, fun ⟨a, m⟩ => ?_, fun h ⟨p, hp⟩ => ?_⟩
  · obtain ⟨φ, φc, φ0, φu⟩ : ∃ φ : ℂ → ℂ, Continuous φ ∧ φ 0 = a ∧ ∀ w, u a (φ w) = w := ⟨fun w => a - w * (a - b), by fun_prop, by simp, by simp [hu, b0 a m]⟩
    have aC : a ∈ C a := (mC a a).2 fun a' n k => mul_self_pos.2 (hb a' k a (by simp [m]) n)
    have ev : ∀ e : ℂ, Tendsto (fun r : ℝ => r * e) (Ultrafilter.of (𝓝[>] (0 : ℝ))) (𝓝 0) := fun e => (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left ((Ultrafilter.of_le _).trans nhdsWithin_le_nhds)
    have e0 : ∀ᶠ r : ℝ in Ultrafilter.of (𝓝[>] (0 : ℝ)), 0 < r := Ultrafilter.of_le _ self_mem_nhdsWithin
    obtain ⟨z, -, hz⟩ := isCompact_univ.ultrafilter_le_nhds ((Ultrafilter.of (𝓝[>] (0 : ℝ))).map fun r : ℝ => s (φ (r * (-1 - I)))) (by simp)
    have e1 := fun e => (φc.tendsto' _ _ φ0).comp (ev e)
    have πz : π z = i a := tendsto_nhds_unique_of_eventuallyEq ((c.tendsto z).comp hz) ((oe.continuous.tendsto a).comp (e1 _)) ((e0.and (e1 _ ((Co a).mem_nhds aC))).mono fun r o => s2 _ (CV a _ o.2 (.inr (by simp [φu, o.1.ne']))))
    refine ⟨z, πz, smul_eq_self_of_preconnected_closure c ob _ z fun O o => ?_⟩
    obtain ⟨r, r0, k⟩ := Metric.mem_nhds_iff.1 (φc.tendsto' _ _ φ0 (inter_mem ((Co a).mem_nhds aC) (oe.continuous.tendsto a (πz ▸ o))))
    have k1 : ∀ w ∈ Metric.ball 0 r ∩ slitPlane, φ w ∈ V := fun w o => CV a _ (k o.1).1 ((φu w).symm ▸ o.2)
    have k2 : ∀ w ∈ Metric.ball 0 r ∩ {w | w.re < 0}, φ w ∈ W a := fun w o => ⟨(k o.1).1, (congrArg re (φu w)).trans_lt o.2⟩
    have e2 := fun e => e0.and (ev e (Metric.ball_mem_nhds _ r0))
    obtain ⟨v, v0, v1⟩ := (e2 (-1 + I)).exists
    obtain ⟨w, w0, w1⟩ := (e2 1).exists
    simp only [mul_one] at w1
    refine ⟨(s ∘ φ) '' (Metric.ball 0 r ∩ slitPlane) ∪ (t a ∘ φ) '' (Metric.ball 0 r ∩ {w | w.re < 0}), ?_, (((((convex_ball 0 r).starConvex w1).inter (starConvex_ofReal_slitPlane w0)).isPathConnected ⟨w1, ofReal_mem_slitPlane.2 w0⟩).isConnected.2.image _ (s1.comp φc.continuousOn k1)).union' ⟨_, ⟨_, ⟨v1, .inr (by simp [v0.ne'])⟩, rfl⟩,
      ⟨_, ⟨v1, by simpa⟩, (t3 a _ (k2 _ ⟨v1, by simpa⟩) (by simpa [φu])).symm⟩⟩ (((convex_ball 0 r).inter (convex_halfSpace_re_lt 0)).isPreconnected.image _ ((t1 a).comp φc.continuousOn k2)),
      mem_closure_of_tendsto hz ((e2 _).mono fun w o => .inl ⟨_, ⟨o.2, .inr (by simp [o.1.ne'])⟩, rfl⟩), mem_closure_of_tendsto (Tendsto.const_smul hz _) ((e2 _).mono fun w o => .inr ⟨_, ⟨o.2, by simpa using o.1⟩,
        (hg a _ ⟨k2 _ ⟨o.2, by simpa using o.1⟩, by simpa [φu] using o.1⟩).symm⟩)⟩
    rintro _ (⟨w, o, rfl⟩ | ⟨w, o, rfl⟩)
    exacts [(congrArg (· ∈ O) (s2 _ (k1 w o))).mpr (k o.1).2, (congrArg (· ∈ O) (t2 a _ (k2 w o))).mpr (k o.1).2]
  generalize hΓ : Subgroup.closure (range fun a : S => g a) = Γ
  obtain ⟨p, hp, p0, p1⟩ : ∃ p : C(ℝ, Y), (∀ r, π (p r) ∈ i '' (S : Set ℂ)ᶜ) ∧ p 0 = s x ∧ p 1 = h • s x := ⟨⟨_, p.continuous_extend⟩, fun r => hp _, p.extend_zero, p.extend_one⟩
  choose q q1 q2 using hp
  have qc : Continuous q := oe.isInducing.continuous_iff.2 ((c.comp p.continuous).congr fun r => (q2 r).symm)
  have cp : ∀ a ∈ S, ∀ z ∈ W a, z ∈ V → ∀ y, y ∈ MulAction.orbit Γ (t a z) ↔ y ∈ MulAction.orbit Γ (s z) := fun a m z o o' => Set.ext_iff.1 (MulAction.orbit_eq_iff.2 ((((mV z).1 o' a m).resolve_left o.2.not_gt).lt_or_gt.elim
    (fun l => ⟨⟨_, hΓ ▸ Subgroup.subset_closure ⟨⟨a, m⟩, rfl⟩⟩, hg a z ⟨o, l⟩⟩) fun l => ⟨1, (one_smul ..).trans (t3 a z o l)⟩))
  have mo : ∀ (k : G) y, ∀ z ∉ S, π y = i z → (k • y ∈ MulAction.orbit Γ y ↔ k ∈ Γ) := fun k y z o e => ⟨fun ⟨γ, l⟩ => inv_mul_eq_one.1 (fr _ y ⟨z, o, e.symm⟩ ((mul_smul ..).trans (inv_smul_eq_iff.2 l.symm))) ▸ γ.2, fun l => ⟨⟨k, l⟩, rfl⟩⟩
  let R := fun z y => (z ∈ V → y ∈ MulAction.orbit Γ (s z)) ∧ ∀ a ∈ S, z ∈ W a → y ∈ MulAction.orbit Γ (t a z)
  have R1 : ∀ z ∈ V, ∀ y, R z y ↔ y ∈ MulAction.orbit Γ (s z) := fun z o y => ⟨(·.1 o), fun l => ⟨fun _ => l, fun a m k => (cp a m z k o y).2 l⟩⟩
  have lc : IsLocallyConstant fun r => R (q r) (p r) := (IsLocallyConstant.iff_eventually_eq _).2 fun r => by
    obtain ⟨A, f, a1, a2, a3, a4⟩ : ∃ A f, IsOpen A ∧ q r ∈ A ∧ ContinuousOn f A ∧ ∀ z ∈ A, π (f z) = i z ∧ ∀ y, R z y ↔ y ∈ MulAction.orbit Γ (f z) := (em _).elim (fun o => ⟨V, s, Vo, o, s1, fun z o => ⟨s2 z o, R1 z o⟩⟩) fun o => by
      obtain ⟨a, m, l, l'⟩ : ∃ a ∈ S, (u a (q r)).re ≤ 0 ∧ (u a (q r)).im = 0 := by simpa [mV] using o
      refine ⟨_, _, Wo a, ⟨(mC ..).2 fun a' n k => ?_, l.lt_of_ne fun e => q1 r (by simpa [← show a = q r by simpa [hu, b0 a m, sub_eq_zero] using ext (w := 0) e l'])⟩, t1 a, fun z o => ⟨t2 a z o, fun y => (em _).elim
        (fun k => (R1 z k y).trans (cp a m z o k y).symm) fun k => ⟨(·.2 a m o), fun l => ⟨(k · |>.elim), fun a' m' o' => (eq_or_ne a' a).elim (· ▸ l) fun n => (k (CV a' z o'.1 (.inr (left_ne_zero_of_mul ((mC a z).1 o.1 a' n m').ne')))).elim⟩⟩⟩⟩
      have := b0 a m
      have := b0 a' k
      rw [show u a' (q r) = (1 - u a (q r)) * u a' a + u a (q r) by simp only [hu]; field]
      simpa [l', mul_assoc] using mul_pos (sub_pos.2 (l.trans_lt one_pos)) (mul_self_pos.2 (hb a' k a (by simp [m]) n))
    obtain ⟨N, n1, n2, n3⟩ := locallyConnectedSpace_iff_connected_subsets.1 inferInstance r _ ((a1.preimage qc).mem_nhds a2)
    obtain ⟨k, e⟩ := df n2 (a3.comp qc.continuousOn n3) p.continuous.continuousOn fun r o => ⟨_, q1 r, (a4 _ (n3 o)).1, (q2 r).symm⟩
    have : ∀ r ∈ N, R (q r) (p r) ↔ k ∈ Γ := fun r o => e r o ▸ ((a4 _ (n3 o)).2 _).trans (mo _ _ _ (q1 r) (a4 _ (n3 o)).1)
    exact mem_of_superset n1 fun r' o => propext ((this r' o).trans (this r (mem_of_mem_nhds n1)).symm)
  have := lc.apply_eq_of_preconnectedSpace 0 1
  have xV := (mV x).2 fun a m => .inr (hx' a m)
  rw [oe.injective ((q2 0).trans (p0.symm ▸ hx.symm)), oe.injective ((q2 1).trans (p1.symm ▸ (πg ..).trans hx.symm)), R1 x xV, R1 x xV, p0, p1, mo _ _ x xS hx.symm] at this
  exact this ▸ MulAction.mem_orbit_self _
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.I
