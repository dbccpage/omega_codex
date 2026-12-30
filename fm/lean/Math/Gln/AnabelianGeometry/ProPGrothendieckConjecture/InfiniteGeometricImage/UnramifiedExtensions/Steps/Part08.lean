import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.MultiplierUniqueness

noncomputable section
namespace ProPGrothendieck.SO.W
open Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃ ProPGrothendieck.IR ProPGrothendieck.SO.M Multiplicative
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
variable {p : ℕ} [Fact p.Prime]
theorem eq_conj_of_eq_on_open_subgroup {Y : ClosedProPSurfaceGroup p} {Z : Subgroup Y.Q} (o : IsOpen (Z : Set Y.Q)) {k : MulAut Y.Q} {z} (f : ∀ v ∈ Z, k v = z * v * z⁻¹) : k = MulAut.conj z := MulEquiv.ext fun y => by
  have := eq_one_of_centralizes_openSubgroup Y (⟨Z, o⟩ ⊓ OpenSubgroup.comap (MulAut.conj y).toMonoidHom (show Continuous fun v => y * v * y⁻¹ by fun_prop) ⟨Z, o⟩) (y⁻¹ * z⁻¹ * k y * z) fun v m => by
    have b := f (y * v * y⁻¹) m.2
    rw [map_mul, map_mul, f v m.1, map_inv] at b
    calc _ = y⁻¹ * z⁻¹ * (k y * (z * v * z⁻¹) * (k y)⁻¹) * (k y * z) := by group
      _ = _ := by rw [b]; group
  calc _ = z * y * (y⁻¹ * z⁻¹ * k y * z) * z⁻¹ := by group
    _ = _ := by simp [this]
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
theorem exists_continuous_multiplier_hom {Y : ClosedProPSurfaceGroup p} {α : E →* MulAut Y.Q} (c : Continuous fun z : E × Y.Q => α z.1 z.2) : ∃ u : E →* ℤ_[p]ˣ, Continuous u ∧ (∀ e, HasMultiplier₂ (α e) (u e)) ∧ ∀ e, α e ∈ MulAut.conj.range → u e = 1 := by
  obtain ⟨I, hI⟩ := U.exists_isIntersectionPairingFamily C.intersection_numbers_exist Y
  choose w hw using fun e => U.exists_hasMultiplier_of_continuous hI (k := α e) (c.comp (.prodMk_right e))
  obtain ⟨v, rfl⟩ : ∃ v : E →* ℤ_[p]ˣ, ⇑v = w := ⟨.mk' w fun e f => multiplier_unique (hw _) (map_mul α e f ▸ C.multiplier_Hm_mul (hw e) (hw f)), rfl⟩
  have cα : ∀ y, Continuous (α · y) := fun y => c.comp (.prodMk_left y)
  have c1 : Continuous fun e => (v e : ℤ_[p]) := by
    obtain ⟨f, g, a, b, o⟩ := FinitelyGeneratedFields.et_ex_one Y.sf
    refine .congr ?_ fun e => ((hw e).2 f g a b).trans (by rw [o, mul_one])
    have a := fun y => continuous_toAdd.comp (a.comp (cα y))
    have b := fun y => continuous_toAdd.comp (b.comp (cα y))
    exact continuous_finsetSum _ fun i _ => ((a _).mul (b _)).sub ((a _).mul (b _))
  have cv : Continuous v := Units.continuous_iff.2 ⟨c1, (c1.comp continuous_inv).congr fun e => by simp⟩
  exact ⟨v, cv, hw, fun e ⟨y, m⟩ => multiplier_unique (hw e) (m ▸ C.hasMultiplier_conj_one y)⟩
omit [Fact p.Prime] in
theorem eventually_exists_inv_mul_mem_of_isClosed [CompactSpace E] {N J : Subgroup E} [J.Normal] (cN : IsClosed (N : Set E)) (cJ : IsClosed (J : Set E)) (h : ∀ᶠ g in 𝓝 1, ∃ q ∈ J, q * g ∈ N) {P : N → Prop} (k : ∀ᶠ n in 𝓝 1, P n) : ∀ᶠ g in 𝓝 1, ∃ n, P n ∧ n.1⁻¹ * g ∈ J := by
  have : CompactSpace N := isCompact_iff_compactSpace.1 cN.isCompact
  let φ := (QuotientGroup.mk' J).comp N.subtype
  have c : Continuous φ.rangeRestrict := (continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _
  have o : IsOpen (φ.range : Set (E ⧸ J)) := φ.range.isOpen_of_mem_nhds (g := ((1 : E) : E ⧸ J)) (mem_of_superset (QuotientGroup.isOpenMap_coe.image_mem_nhds h) (by
    rintro _ ⟨g, ⟨q, a, b⟩, rfl⟩; exact ⟨⟨_, b⟩, by simp [φ, (QuotientGroup.eq_one_iff q).2 a]⟩))
  exact mem_of_superset (continuous_quotient_mk'.continuousAt.preimage_mem_nhds ((o.isOpenMap_subtype_val.comp (MonoidHom.isOpenQuotientMap_of_isQuotientMap (c.isClosedMap.isQuotientMap c φ.rangeRestrict_surjective)).isOpenMap).image_mem_nhds k))
    fun g ⟨n, a, b⟩ => ⟨n, a, QuotientGroup.eq.1 b⟩
omit [Fact p.Prime] [IsTopologicalGroup E] in
theorem eventually_nhds_one_iff_of_isOpenQuotientMap {G : Type} [Group G] [TopologicalSpace G] {R : OpenSubgroup E} {m : R.toSubgroup →* G} (om : IsOpenQuotientMap m) {P : G → Prop} : (∀ᶠ g in 𝓝 1, P g) ↔ ∀ᶠ e in 𝓝 1, ∃ h : e ∈ R.toSubgroup, P (m ⟨e, h⟩) := by
  rw [← map_one m, ← om.map_nhds_eq, eventually_map, ← (map_nhds_subtype_coe_eq_nhds R.one_mem (R.isOpen.mem_nhds R.one_mem) :), eventually_map]
  exact eventually_congr (.of_forall fun e => ⟨fun h => ⟨e.2, h⟩, fun h => h.2⟩)
omit [TopologicalSpace E] [IsTopologicalGroup E] in
theorem level_action_If_of_iw {Q : Type} [Group Q] [TopologicalSpace Q] {j : Q →* E} {Γ} {l : W.UnmarkedLevel p Q} {α : E →* MulAut l.Y.Q} (h : ∀ e c, IR.InducesOnLevel j l e c ↔ c = α e) (i : IsInfiniteOnLevel j Γ l) : HasInfiniteOuterImage α Γ := by
  rw [HasInfiniteOuterImage, ← infinite_outer_classes_iff_relIndex_eq_zero]
  simp only [IsInfiniteOnLevel, h] at i
  exact fun S => let ⟨e, a, b⟩ := i.2 S; ⟨_, ⟨e, a, rfl⟩, b⟩
set_option maxHeartbeats 400000 in
theorem frameNodesOnTwoLevels_of {𝒜} (k0 : K0 𝒜) (ka : LevelMultipliersFinite 𝒜) (kl : FrameOfLevel 𝒜) (vf : VF' 𝒜) (sn : SN' 𝒜) (mu : MU' 𝒜) (sc : W.NodeGivesGraph) (ef : W.FormOfEdge) (nf : M.FamilyOfFiniteOrbit) (ow : SurfaceGraphMultiplier.MultiplierLinesOrthogonal) : FrameNodesOnTwoLevels 𝒜 := by
  intro p _ Q E _ _ _ _ _ _ _ _ _ _ _ j κ Γ hp ar P hP rf l₀ l le i₀ i n₀ n
  obtain ⟨cj, ij, hκ, nΓ, cΓ, X, _, _, _, _, _, π, -, hk⟩ := k0 p _ E j κ Γ hp ar
  have cκ : Continuous fun z : E × Q => κ z.1 z.2 := (cj.isClosedEmbedding ij).isInducing.continuous_iff.2 (by simp only [Function.comp_def, hκ]; fun_prop)
  have kc : ∀ e, Continuous (κ e) := fun e => cκ.comp (.prodMk_right e)
  have kq : IsStableUnderAction κ (⋃₀ {{1}}) := fun e x m => by simpa using m
  have lev : ∀ l : W.UnmarkedLevel p Q, IsInfiniteOnLevel j Γ l → ¬ NoFiniteCyclicOrbitOnLevel j l → ∃ (α : E →* MulAut l.Y.Q) (u : E →* ℤ_[p]ˣ), (∀ e c, l.In (κ e) c ↔ c = α e) ∧ (∀ e, HasMultiplier₂ (α e) (u e)) ∧ HasInfiniteOuterImage α Γ ∧ In l.Y ≤ α.range ∧
      ∃ (k : ℕ) (G : AbsoluteGrothendieck.MarkedGraphOfGroups.CuspidalGraphOfGroups l.Y.Q k 0), G.Good p (AbsoluteGrothendieck.NodalSurfaceGroup.nl _) l.Y.g ∧ G.Rig ∧ (∀ᶠ e in 𝓝 1, SurfaceGraphMultiplier.KeepsFlagsWithExponent (α e) (u e) G) ∧ ∃ x ≠ 1, ∀ᶠ e in 𝓝 1, ∃ g, AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p x (u e : ℤ_[p]ˣ) (g⁻¹ * α e x * g) := fun l i n => by
    have ko : IsStableUnderAction κ l.O := fun e => i.1.2 _ (kc e)
    obtain ⟨α, a⟩ := exists_action_on_level₂ l kc kq ko
    replace a := fun e => (a e).2
    obtain ⟨u, cu, hu, u1⟩ := exists_continuous_multiplier_hom (continuous_action_on_level cκ ko a)
    have uj : ∀ q ∈ l.O, u (j q) = 1 := fun q m => u1 _ ⟨_, (action_inclusion_eq_conj₂ ko a ij hκ ⟨q, m⟩).symm⟩
    have := l.O.toSubgroup.quotient_finite_of_isOpen l.O.isOpen
    have f := level_action_If_of_iw (fun e d => (inducesOnLevel_iff ij hκ e d).trans (a e d)) i
    have inn : In l.Y ≤ α.range := by rintro _ ⟨q, rfl⟩; obtain ⟨q, rfl⟩ := l.sur q; exact ⟨_, action_inclusion_eq_conj₂ ko a ij hκ q⟩
    obtain ⟨S, s1, s2, s3, s4⟩ := exists_invariant_orthogonal_family₂ cκ ko a ij hκ nf cΓ cu (fun q m => ⟨uj q m, (hk.ge ⟨q, rfl⟩).2⟩) (fun e m => (ka p Q E j κ Γ hp ar (u ^ l.O.toSubgroup.index) (cu.pow _) (sup_le (by
      rintro _ ⟨q, rfl⟩; simpa using uj _ (l.O.toSubgroup.pow_index_mem q)) fun e m => by
        simp [u1 e ⟨1, MulEquiv.ext (l.sur.forall.2 fun s => by simpa using (a e _).2 rfl s s (by rw [m]; rfl))⟩]) e m).of_pow Subgroup.index_ne_zero_of_finite) hu f n
    obtain ⟨k, G, -, gd, rg, -, kp, w⟩ := sc p l.Y E α u S (continuous_action_on_level cκ ko a) inn hu s1 s2 s3 s4
    obtain ⟨x, m⟩ := s1
    obtain ⟨t, g, w⟩ := w x m
    refine ⟨α, u, a, hu, f, inn, k, G, gd, rg, kp, G.c t, fun o => s2 (conj_eq_one_iff.1 (b0_one (o ▸ w)) ▸ m), kp.mono fun e ⟨I, a, f, _, b⟩ => ?_⟩
    obtain ⟨d, -, o⟩ := b (.inl (t, true))
    exact ⟨_, by rwa [a] at o⟩
  obtain ⟨α₀, u₀, a₀, h₀, f₀, -, -, -, -, -, -, x₀, x1, x2⟩ := lev l₀ i₀ n₀
  obtain ⟨α, u, a, hu, f, inn, k₁, G₁, gd₁, rg₁, kp₁, ne⟩ := lev l i n
  have ko : IsStableUnderAction κ l.O := fun e => i.1.2 _ (kc e)
  obtain ⟨O, φ, cO, hφ, φ0, φ1⟩ := ef p l₀.Y E α₀ u₀ (continuous_action_on_level cκ (fun e => i₀.1.2 _ (kc e)) a₀) h₀ x₀ x1 x2
  obtain ⟨R, E₁, _, _, _, _, _, m, j1, κ1, Γ1, om, ar1, i1, km, rfl⟩ := kl p Q E j κ Γ hp ar P _ hP rf kq l α i.1 a f
  obtain ⟨c1, i2, h1, -, -, _, _, _, _, _, _, _, -, hk1⟩ := k0 p _ E₁ j1 κ1 _ hp ar1
  obtain ⟨u1, cu1, hu1, uj⟩ := exists_continuous_multiplier_hom (α := κ1) ((c1.isClosedEmbedding i2).isInducing.continuous_iff.2 (by simp only [Function.comp_def, h1]; fun_prop))
  have um : ∀ e, u1 (m e) = u e := fun e => multiplier_unique (km e ▸ hu1 (m e)) (hu e)
  have kj : ∀ q, κ1 (j1 q) = MulAut.conj q := fun q => MulEquiv.ext fun y => i2 (by rw [h1]; simp)
  have up : ∀ {k} {G : AbsoluteGrothendieck.MarkedGraphOfGroups.CuspidalGraphOfGroups l.Y.Q k 0}, (∀ᶠ e in 𝓝 1, SurfaceGraphMultiplier.KeepsFlagsWithExponent (α e) (u e) G) → ∀ᶠ e in 𝓝 1, SurfaceGraphMultiplier.KeepsFlagsWithExponent (κ1 e) (u1 e) G := fun h => (eventually_nhds_one_iff_of_isOpenQuotientMap om).2 ((h.and (R.isOpen.mem_nhds R.one_mem)).mono fun e o => ⟨o.2, by rw [km, um]; exact o.1⟩)
  obtain ⟨e₀, inf⟩ := om.surjective.exists.1 (mu p _ _ _ _ G₁ _ hp (C.proP_surfaceGroup l.Y) gd₁ rg₁ E₁ j1 κ1 _ ar1 u1 cu1 (up kp₁) uj i1)
  obtain ⟨k, G, k1, gd, rg, pe, kp, w⟩ := sc p l.Y E α u {x | x ≠ 1 ∧ ∀ᶠ e in 𝓝 1, ∃ g, AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p x (u e : ℤ_[p]ˣ) (g⁻¹ * α e x * g)} (continuous_action_on_level cκ ko a) inn hu ne (fun o => o.1 rfl)
    (fun x s y t => let ⟨e, b, d⟩ := exists_not_isOfFinOrder_of_eventually ⟨_, um e₀ ▸ inf⟩ (s.2.and t.2); ow p l.Y _ _ (hu e) d x y ⟨1, one_ne_zero, by simpa using b.1⟩ ⟨1, one_ne_zero, by simpa using b.2⟩) fun d x s =>
      ⟨mt (map_eq_one_iff _ (α d).injective).1 s.1, (((show Continuous fun e => d⁻¹ * e * d by fun_prop).tendsto' 1 1 (by simp)).eventually s.2).mono fun e ⟨g, o⟩ => ⟨α d g, by simpa using AbsoluteGrothendieck.MarkedGraphOfGroups.padicPower_map (α d).toMonoidHom (hu d).1 o⟩⟩
  refine ⟨k, G, k1, gd, rg, fun e c o => (a e c).1 ((inducesOnLevel_iff ij hκ e c).1 o) ▸ pe e, fun v o => ?_⟩
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
  obtain ⟨ρ, cρ, hρ⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift l.q (l₀.q.comp (Subgroup.inclusion le)) l.con l.sur (l₀.con.comp (continuous_subtype_val.subtype_mk _)) (level_map_eq_one_of_level_eq_one l₀ l (.id Q) continuous_id (fun _ x => x) fun _ x => le x)
  have ρα : ∀ e y, ρ (α e y) = α₀ e (ρ y) := fun e => l.sur.forall.2 fun s => by rw [← (a e _).2 rfl s ⟨_, ko e _ s.2⟩ rfl, hρ, hρ]; exact (a₀ e _).2 rfl _ _ rfl
  replace o : IsOpen ((G.D v).map ρ : Set l₀.Y.Q) := Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset (o.mem_nhds ⟨1, ⟨1, rfl, by simp⟩, map_one _⟩) (by
    rintro _ ⟨s, ⟨t, b, d⟩, rfl⟩; exact ⟨_, d, (hρ t).trans (congrArg l₀.q (Subtype.ext b))⟩))
  obtain ⟨β, hβ⟩ : ∃ β : E₁ →* MulAut l₀.Y.Q, ∀ e, β (m e) = α₀ e := ⟨m.liftOfSurjective om.surjective ⟨α₀.comp R.toSubgroup.subtype, fun e b => (eq_conj_of_eq_on_open_subgroup o (z := 1) (by
    rintro _ ⟨y, -, rfl⟩; simpa [← km, show m e = 1 from b] using (ρα e y).symm)).trans (map_one _)⟩, fun e => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ e⟩
  replace ρα : ∀ g y, ρ (κ1 g y) = β g (ρ y) := om.surjective.forall.2 fun e y => by rw [km, hβ, ρα]
  obtain ⟨M, ι, N, j', κ', cι, iι, rι, -, -, cN, ar', hι, bY, ev, cs⟩ := vf p _ _ _ _ G _ hp (C.proP_surfaceGroup l.Y) gd rg E₁ j1 κ1 _ ar1 u1 cu1 (up kp) uj v
  have : CompactSpace N := isCompact_iff_compactSpace.1 cN.isCompact
  have : j1.range.Normal := ⟨by rintro _ ⟨q, rfl⟩ g; exact ⟨_, h1 g q⟩⟩
  replace ev := fun P => eventually_exists_inv_mul_mem_of_isClosed (P := P) cN (isCompact_range c1).isClosed (J := j1.range) (ev.mono fun g ⟨q, b⟩ => ⟨_, ⟨q, rfl⟩, b⟩)
  rw [← rι] at o
  have inf' : HasInfiniteOuterImage κ' (((Γ.subgroupOf R.toSubgroup).map m).subgroupOf N) := by
    by_contra z
    have : (MulAut.conj : l₀.Y.Q →* _).range.Normal := ⟨by rintro _ ⟨q, rfl⟩ g; exact ⟨g q, MulEquiv.ext fun y => by simp⟩⟩
    have sl : ∀ g y, (∀ d, κ1 g (ι d) = y * ι d * y⁻¹) → g ∈ MulAut.conj.range.comap β := fun g y h => ⟨ρ y, (eq_conj_of_eq_on_open_subgroup o (by rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩; simp [← ρα, h])).symm⟩
    generalize eΓ : (Γ.subgroupOf R.toSubgroup).map m = Γ1 at *
    rw [HasInfiniteOuterImage, ← Subgroup.relIndex_comap] at z f₀
    have z1 : (MulAut.conj.range.comap β).relIndex (Γ1 ⊓ N) ≠ 0 := fun b => z (Subgroup.relIndex_eq_zero_of_le_left (K := (MulAut.conj.range.comap β).comap N.subtype) (fun n ⟨y, d⟩ => sl _ (ι y) fun t => by simp [hι, ← d]) (by
      rwa [Subgroup.relIndex_comap, Subgroup.subgroupOf_map_subtype]))
    have := (N ⊔ j1.range).quotient_finite_of_isOpen (Subgroup.isOpen_of_mem_nhds _ (g := 1) ((ev (fun _ => True) (.of_forall fun _ => trivial)).mono fun g ⟨n, _, b⟩ => mul_inv_cancel_left n.1 g ▸ Subgroup.mul_mem_sup n.2 b))
    have := (N ⊔ j1.range).finiteIndex_of_finite_quotient
    have := R.toSubgroup.finiteIndex_of_finite_quotient
    rw [← Subgroup.relIndex_sup_right] at z1
    have z2 := Subgroup.relIndex_ne_zero_trans (L := Γ1) (mt (Subgroup.relIndex_eq_zero_of_le_right (K := (N ⊔ j1.range) ⊓ Γ1) fun g b => by
      obtain ⟨n, t, _, ⟨q, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 b.1
      exact Subgroup.mul_mem_sup ⟨(Γ1.mul_mem_cancel_right (hk1.ge ⟨q, rfl⟩).2).1 b.2, t⟩ (sl _ q fun d => by simp [kj])) z1) (by rw [Subgroup.inf_relIndex_right]; exact Subgroup.FiniteIndex.index_ne_zero)
    rw [← eΓ, ← Subgroup.relIndex_comap, Subgroup.comap_comap, show β.comp m = α₀.comp R.toSubgroup.subtype from MonoidHom.ext hβ, ← Subgroup.comap_comap, Subgroup.relIndex_comap, Subgroup.subgroupOf_map_subtype] at z2
    exact Subgroup.relIndex_ne_zero_trans z2 (by rw [Subgroup.inf_relIndex_left]; exact Subgroup.FiniteIndex.index_ne_zero) f₀
  rcases sn p M N j' κ' _ ar' (u1.comp N.subtype) (cu1.comp continuous_subtype_val) bY inf' with ⟨G', -, -, nc, kp'⟩ | ⟨-, z⟩
  · have y1 : G'.c 0 ≠ 1 := fun e => nc ⟨M.o, 1, by rw [e]; exact one_mem _⟩
    obtain ⟨t, g, b⟩ := w (ι (G'.c 0)) ⟨mt (map_eq_one_iff _ iι).1 y1, ((eventually_nhds_one_iff_of_isOpenQuotientMap om).1 (ev _ kp')).mono fun e ⟨h, n, ⟨I, a, f, _, b⟩, q, t⟩ => by
      obtain ⟨d, -, b⟩ := b (.inl (0, true))
      rw [a] at b
      rw [← km ⟨e, h⟩, ← um ⟨e, h⟩, ← mul_inv_cancel_left n.1 (m _), ← t, map_mul, map_mul, uj _ ⟨q, (kj q).symm⟩, kj, mul_one]
      exact ⟨κ1 n q * ι (f _ * d), by simpa [hι, mul_assoc, AbsoluteGrothendieck.MarkedGraphOfGroups.CuspidalGraphOfGroups.c] using AbsoluteGrothendieck.MarkedGraphOfGroups.padicPower_map ι cι b⟩⟩
    exact nc (cs _ y1 t g b)
  · replace z := z (O.comap (ρ.comp ι)) (φ ∘ ρ ∘ ι) (cO.1.preimage (cρ.comp cι)) ⟨hφ.1.comp (cρ.comp cι), fun y => hφ.2.1 _, fun y b t d => by simpa using hφ.2.2 _ b _ d⟩
      (((continuous_subtype_val.tendsto' (1 : N) 1 rfl).eventually ((eventually_nhds_one_iff_of_isOpenQuotientMap om (P := fun g => φ ∘ β g = φ)).2 ((φ1.and (R.isOpen.mem_nhds R.one_mem)).mono fun e o => ⟨o.2, by rw [hβ]; exact o.1⟩))).mono
        fun n b => funext fun y => by simpa [← hι, ρα] using congrFun b (ρ (ι y)))
    refine φ0 (funext fun y => (em _).elim (fun b => ?_) (hφ.2.1 y))
    have := Subgroup.quotient_finite_of_isOpen _ o
    obtain ⟨r, r0, -, _, ⟨t, rfl⟩, d⟩ := (ι.range.map ρ).exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite y
    have : φ (y ^ r) = r • φ y := congrArg toAdd (map_pow (MonoidHom.mk' (M := O) (fun s => ofAdd (φ s)) fun s t => hφ.2.2 _ s.2 _ t.2) ⟨y, b⟩ r)
    simpa [← d, show φ (ρ (ι t)) = 0 from congrFun z t, r0.ne'] using this
end ProPGrothendieck.SO.W
