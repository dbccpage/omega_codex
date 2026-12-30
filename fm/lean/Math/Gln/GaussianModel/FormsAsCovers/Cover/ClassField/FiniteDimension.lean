import Gln.GaussianModel.FormsAsCovers.Cover.ClassField.ClassField

noncomputable section
namespace FormsAsCovers.Cover.ClassField
open GaussianFoundations GaussianFoundations.Galois Filter Topology Powers NumberField Set
open GaussianFoundations.Ideles (U level)
open FormsAsCovers.Graph (base)
open scoped Pointwise

variable {Z Y Y' : GaussianFoundations.Flow}

variable (Z) in
def NoSmallConnected : Prop := ∃ V ∈ 𝓝 (1 : Z), ∀ S : Subgroup Z, ↑S ⊆ V → IsPreconnected (S : Set Z) → S = ⊥

theorem NoSmallConnected.of_lie (h : Z.Lie) : NoSmallConnected Z := h.imp fun _ => .imp_right fun h S sub _ => h S sub

theorem NoSmallConnected.finiteDim (h : NoSmallConnected Z) : FiniteDim Z := by
  obtain ⟨V, nhd, h⟩ := h
  obtain ⟨Y, f, lie, small⟩ := Integers.exists_lie_hom nhd
  obtain ⟨σ, faithful⟩ := LanglandsGroupTheory.Profiles.exists_faithful lie
  have : TotallyDisconnectedSpace f.1.ker := totallyDisconnectedSpace_iff_connectedComponent_one.2 <| congrArg SetLike.coe <|
    ((Subgroup.connectedComponentOfOne f.1.ker).map_eq_bot_iff_of_injective f.1.ker.subtype_injective).1 <|
      h _ (image_subset_iff.2 fun z _ => small z z.2) (isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn)
  exact ⟨⟨σ.ι, σ.hom.comp f.1.1, σ.continuous.comp f.1.continuous, fun z => (congrArg σ.hom (map_inv f z)).trans (σ.unitary _),
    fun t => (congrArg σ.hom (f.map_real t)).trans (σ.real t)⟩,
    fun T sub => totallyDisconnectedSpace_subtype_iff.1 this T fun z m => faithful _ ((f.pos_map z).trans (sub m).1) (sub m).2⟩

theorem NoSmallConnected.of_pair (a : Z →ₜ* Y) (b : Z →ₜ* Y') (inj : ∀ z, a z = 1 → b z = 1 → z = 1) : NoSmallConnected Y → NoSmallConnected Y' → NoSmallConnected Z
  | ⟨_, u, h⟩, ⟨_, v, k⟩ => ⟨_, inter_mem (a.continuous.tendsto' 1 1 (map_one a) u) (b.continuous.tendsto' 1 1 (map_one b) v), fun S sub c => eq_bot_iff.2 fun z m =>
    inj z ((S.map_eq_bot_iff.1 (h (S.map a.1) (image_subset_iff.2 fun _ m => (sub m).1) (c.image _ a.continuous.continuousOn))) m)
      ((S.map_eq_bot_iff.1 (k (S.map b.1) (image_subset_iff.2 fun _ m => (sub m).2) (c.image _ b.continuous.continuousOn))) m)⟩

section
variable {K : Type} [Field K] [NumberField K] (f : Ideles.Class K →ₜ* Z)

theorem eq_bot_of_units {S : Subgroup Z} (le : S ≤ (U K 1).map f.1) (c : IsPreconnected (S : Set Z)) : S = ⊥ := eq_bot_iff.2 fun z m => by_contra fun ne => by
  obtain ⟨N, nz, far⟩ := Ideles.exists_U_subset (f.continuous.tendsto' 1 1 (map_one f) (isOpen_ne.mem_nhds (Ne.symm ne)))
  have : CompactSpace (level K 1) := isCompact_iff_compactSpace.1 Ideles.isCompact_level
  let g := (f.1.comp (QuotientGroup.mk' _)).comp (level K 1).subtype
  have cont : Continuous g.rangeRestrict := ((f.continuous.comp QuotientGroup.continuous_mk).comp continuous_subtype_val).subtype_mk _
  have sub : S ≤ g.range := fun _ m => by obtain ⟨_, ⟨u, m, rfl⟩, e⟩ := le m; exact ⟨⟨u, m⟩, e⟩
  have o : IsOpen ((level K N).subgroupOf (level K 1) : Set (level K 1)) := Subgroup.isOpen_of_mem_nhds (g := 1) _ <| mem_of_superset
    (Continuous.tendsto' (f := fun u : level K 1 => u.1.1 - 1) (by fun_prop) 1 0 (by simp) ((Ideles.isOpen_multiples nz).mem_nhds (zero_mem _))) fun u m =>
      have h := Ideles.mem_level.1 u.2; Ideles.mem_level.2 ⟨h.1, fun v => ⟨(h.2 v).1, by simpa using m v⟩⟩
  replace o : IsOpen (Subgroup.map g.rangeRestrict _ : Set g.range) :=
    (MonoidHom.isOpenQuotientMap_of_isQuotientMap (cont.isClosedMap.isQuotientMap cont g.rangeRestrict_surjective)).isOpenMap _ o
  have : IsPreconnected (Subtype.val ⁻¹' (S : Set Z) : Set g.range) := IsInducing.subtypeVal.isPreconnected_image.1
    ((image_preimage_eq_of_subset (s := (S : Set Z)) (f := ((↑) : g.range → Z)) fun z m => ⟨⟨z, sub m⟩, rfl⟩).symm.subst c)
  obtain ⟨u, mem, e⟩ := this.subset_isClopen ⟨Subgroup.isClosed_of_isOpen _ o, o⟩ ⟨1, S.one_mem, one_mem _⟩ (a := ⟨z, sub m⟩) m
  exact far ⟨u, mem, rfl⟩ (congrArg Subtype.val e)

theorem NoSmallConnected.of_ideles (pos : ∀ c, Z.pos (f c) = Ideles.pos c) (nhd : range f ∈ 𝓝 1) : NoSmallConnected Z := by
  have proper : IsProperMap f := isProperMap_iff_isCompact_preimage.2 ⟨f.continuous, fun _ k =>
    (Ideles.Facts.isCompact_preimage_pos (k.image Z.continuous_pos)).of_isClosed_subset (k.isClosed.preimage f.continuous) fun c m => ⟨_, m, pos c⟩⟩
  let T := ((U K 1).map f.1).comap f.1
  have closed : IsClosed (T : Set (Ideles.Class K)) := (Ideles.isCompact_U.image f.continuous).isClosed.preimage f.continuous
  have zero : ∀ c ∈ T, Ideles.pos c = 0 := fun c ⟨u, m, (e : f u = f c)⟩ => by rw [← pos, ← e, pos, Ideles.pos_of_U m]
  obtain ⟨V, v, lie⟩ := Ideles.lie_quotient (closed := closed) (zero := zero) one_ne_zero (Subgroup.le_comap_map _ _)
  let q := (Ideles.toQuotient T closed zero).map
  obtain ⟨O, sub, o, one⟩ := mem_nhds_iff.1 v
  refine ⟨_, inter_mem nhd ((proper.isClosedMap _ (o.preimage q.continuous).isClosed_compl).compl_mem_nhds fun ⟨c, m, e⟩ => m ?_), fun S small => eq_bot_of_units f fun z m => ?_⟩
  · exact mem_of_eq_of_mem (s := O) (Ideles.toQuotient_eq_one.2 (Subgroup.ker_le_comap f.1 _ e)) one
  obtain ⟨c, rfl⟩ := (small m).1
  exact Ideles.toQuotient_eq_one.1 (((S.comap f.1).map_eq_bot_iff (f := q.1)).1 (lie _ (image_subset_iff.2 fun c m => sub (by_contra fun n => (small m).2 ⟨c, n, rfl⟩))) m)

end

variable {L : Lin} [World L] [Grand.Arith L] {n : ℕ} [Grand.HasField n] [Subsingleton (InfinitePlace (Grand.Fld n))]

theorem noSmall_class (G : Weil (classField L n)) : NoSmallConnected G.Z := by
  have : (G.overLeg (base n)).FiniteIndex := ⟨(G.index_eq (receives_class L n).leg_le).trans_ne Module.finrank_pos.ne'⟩
  let r (z : G.Z) : G.Z.ker := ⟨z / artin G (Ideles.real _ (G.Z.pos z)), by simp⟩
  refine .of_ideles (artin G) (pos_artin G) (mem_of_superset (Continuous.tendsto' (f := r) (by fun_prop) 1 1 (by simp [r])
    (((G.overLeg (base n)).isOpen_of_isClosed_of_finiteIndex (Action.isClosed_fixing ..)).mem_nhds (one_mem _))) fun z m => ?_)
  obtain ⟨c, e⟩ := (mem_overLeg_iff G).1 m
  exact ⟨_, (map_mul ..).trans (eq_div_iff_mul_eq'.1 e)⟩

theorem finiteDim_sup (M : Integers.Cover (Grand.thetaCode L) Z) (N : Integers.Cover (Grand.thetaCode L) Y) (lie : Y.Lie)
    (e : M.field = (classField L n).field ⊔ N.field) : FiniteDim Z := by
  rw [← (classGroup L n).eq] at e
  obtain ⟨a, x⟩ := Maass.Legs.exists_restricts M _ (le_sup_left.trans e.ge)
  obtain ⟨b, y⟩ := Maass.Legs.exists_restricts M N (le_sup_right.trans e.ge)
  have fix {Y} {N : Integers.Cover _ Y} {f z} (r : Maass.Legs.Restricts M N f) (one : f z = 1) : N.field ≤ (M.act z).equalizer (.refl ⊤) :=
    fun _ _ X m => PartialFieldEmb.equalizer_apply.2 ⟨⟨r.le m, trivial⟩, by rw [← r.act_eq z m, one]; exact N.act.one_apply m⟩
  exact (NoSmallConnected.of_pair a b (fun z p q => M.faithful z (by simp [← x.pos_eq, p]) fun _ _ _ m => (PartialFieldEmb.equalizer_apply.1 (sup_le (fix x p) (fix y q) (e.le m))).2)
    (noSmall_class _) (.of_lie lie)).finiteDim

end FormsAsCovers.Cover.ClassField
