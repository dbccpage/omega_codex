import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.FreeBasis

noncomputable section
namespace ProPGrothendieck.SO.V
open MulAction Subgroup Topology Multiplicative Filter PadicInt AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.SO.U (IsUniversalNormHom IsFreeProPQuotient)
variable {p : ℕ} {G H A : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] {U O : Subgroup G} {s : Finset G}
theorem DetectsDegreeTwoClasses.comap (e : H ≃ₜ* G) (h : DetectsDegreeTwoClasses p U) : DetectsDegreeTwoClasses p (U.comap e.toMonoidHom) := ⟨h.1.preimage e.continuous, fun M _ _ ρ c u s t z d => by
  have k : ∀ a ∈ U, e.symm a ∈ U.comap e.toMonoidHom := fun a m => show e (e.symm a) ∈ U by rwa [e.apply_symm_apply]
  obtain ⟨v, hv⟩ := h.2 M (ρ.comp e.symm.toMonoidHom) (fun a b => c (e.symm a) (e.symm b)) (fun a => u (e.symm a)) (s.comp _ e.symm.continuous) t ⟨z.1.comp_continuous (e.symm.continuous.prodMap e.symm.continuous), fun a b k => by
    simp only [map_mul e.symm]; exact z.2 _ _ _⟩ ⟨d.1.comp_continuous (f := fun a : U => (⟨e.symm a, k a a.2⟩ : U.comap e.toMonoidHom)) ((e.symm.continuous.comp continuous_subtype_val).subtype_mk _), fun a m b n => by
    simp only [map_mul e.symm]; exact d.2 _ (k a m) _ (k b n)⟩
  refine ⟨v ∘ e, isCoboundaryOn_top_iff.2 ⟨(isCoboundaryOn_top_iff.1 hv).1.comp_continuous e.continuous, fun a b => ?_⟩⟩
  have : c (e.symm (e a)) (e.symm (e b)) = v (e a) + ρ (e.symm (e a)) (v (e b)) - v (e a * e b) := (isCoboundaryOn_top_iff.1 hv).2 _ _
  simpa using this⟩
theorem map_mem_canonicalSubgroup (e : H ≃ₜ* G) : ∀ y ∈ DetectingSubgroupsIntersection p H, e y ∈ DetectingSubgroupsIntersection p G := fun _ m => mem_sInf.2 fun U h => mem_sInf.1 m (U.comap e.toMonoidHom) ⟨h.1.comap _, h.2.comap e⟩
theorem exists_isCoboundaryOn_of_subtype {M : Type} [AddCommGroup M] {ρ : Representation ℤ G M} {c : G → G → M} {v : U → M} (h : IsCoboundaryOn ⊤ (ρ.comp U.subtype) (fun a b : U => c a b) v) : ∃ u, IsCoboundaryOn U ρ c u :=
  ⟨Function.extend Subtype.val v 0, by simpa only [Subtype.val_injective.extend_apply] using (isCoboundaryOn_top_iff.1 h).1, fun g a k b => by
    have := (isCoboundaryOn_top_iff.1 h).2 ⟨g, a⟩ ⟨k, b⟩
    simp only [← Subtype.val_injective.extend_apply v 0] at this; exact this⟩
theorem Z2.res {M : Type} [AddCommGroup M] {ρ : Representation ℤ G M} {c : G → G → M} (z : Z2 ρ c) (f : H →* G) (k : Continuous f) : Z2 (ρ.comp f) fun a b => c (f a) (f b) :=
  ⟨z.1.comp_continuous (k.prodMap k), fun a b k => by simpa using z.2 _ _ _⟩
theorem DetectsDegreeTwoClasses.trans (h : DetectsDegreeTwoClasses p U) (o : IsOpen (O : Set G)) (k : DetectsDegreeTwoClasses p (O.subgroupOf U)) : DetectsDegreeTwoClasses p O := ⟨o, fun M _ _ ρ c u s t z d =>
  (k.2 M _ _ (u ·) (s.comp U.subtype continuous_subtype_val) t (z.res _ continuous_subtype_val) ⟨d.1.comp_continuous (f := fun a : O.subgroupOf U => (⟨a.1.1, a.2⟩ : O)) ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _),
    fun a m b n => d.2 _ m _ n⟩).elim fun _ q => (exists_isCoboundaryOn_of_subtype q).elim fun v => h.2 M ρ c v s t z⟩
instance normality_property : (DetectingSubgroupsIntersection p G).Normal := ⟨fun _ m g => mem_sInf.2 fun U h => h.1.conj_mem _ (mem_sInf.1 m U h) g⟩
variable [MeasureValuedCocycles.Pf G]
theorem isClosed_canonicalSubgroup : IsClosed (DetectingSubgroupsIntersection p G : Set G) := by rw [DetectingSubgroupsIntersection, coe_sInf]; exact isClosed_biInter fun U h => isClosed_of_isOpen U h.2.1
theorem canonicalSubgroup_sl (o : IsOpen (O : Set G)) (l : DetectingSubgroupsIntersection p G ≤ O) : DetectsDegreeTwoClasses p O := by
  have : Nonempty {U : Subgroup G // U.Normal ∧ DetectsDegreeTwoClasses p U} := ⟨⊤, inferInstance, isOpen_univ, fun _ _ _ _ _ u _ _ _ d => ⟨u, d⟩⟩
  obtain ⟨U, h⟩ := exists_subset_nhds_of_compactSpace (V := fun U : {U : Subgroup G // U.Normal ∧ DetectsDegreeTwoClasses p U} => (U.1 : Set G)) (fun a b => have := a.2.1; have := b.2.1
    ⟨⟨a.1 ⊓ b.1, inferInstance, b.2.2.trans (a.2.2.1.inter b.2.2.1) (inf_subgroupOf_right a.1 b.1 ▸ a2_core a.2.1 a.2.2 b.2.2.1)⟩, fun _ m => m.1, fun _ m => m.2⟩) (fun U => isClosed_of_isOpen _ U.2.2.1) (U := O)
    (by first | exact fun x m => o.mem_nhds (l (mem_sInf.2 fun U h => Set.mem_iInter.1 m ⟨U, h⟩)) | exact o.mem_nhdsSet.2 fun x m => l (mem_sInf.2 fun U h => Set.mem_iInter.1 m ⟨U, h⟩))
  exact ⟨o, fun M _ _ ρ c u s t z d => U.2.2.2 M ρ c u s t z (d.le h)⟩
theorem canonicalSubgroup_le_subgroupOf (o : IsOpen (O : Set G)) : DetectingSubgroupsIntersection p O ≤ (DetectingSubgroupsIntersection p G).subgroupOf O := fun _ m => mem_sInf.2 fun U h => have := h.1; mem_sInf.1 m (U.subgroupOf O) ⟨inferInstance, a2_core h.1 h.2 o⟩
theorem isOpen_normalCore₃ (o : IsOpen (O : Set G)) : IsOpen (O.normalCore : Set G) := (exists_open_normal_subset₂ o O.one_mem).elim fun _ h => have := h.2.1; isOpen_mono (normal_le_normalCore.2 h.2.2) h.1
theorem canonicalSubgroup_map_subtype_normal [U.Normal] : ((DetectingSubgroupsIntersection p U).map U.subtype).Normal := ⟨by
  rintro _ ⟨y, m, rfl⟩ g
  exact ⟨_, map_mem_canonicalSubgroup { MulAut.conjNormal g with
    continuous_toFun := continuous_induced_rng.2 ((continuous_const.mul continuous_subtype_val).mul continuous_const)
    continuous_invFun := continuous_induced_rng.2 ((continuous_const.mul continuous_subtype_val).mul continuous_const) } y m, rfl⟩⟩
theorem kq_mo (o : IsOpen (O : Set G)) (l : O ≤ U) : (DetectingSubgroupsIntersection p O).map O.subtype ≤ (DetectingSubgroupsIntersection p U).map U.subtype := by
  rintro _ ⟨y, m, rfl⟩
  have := profinite_of_isClosed₃ (isClosed_of_isOpen U (isOpen_mono l o))
  exact ⟨⟨y, l y.2⟩, canonicalSubgroup_le_subgroupOf (O := O.subgroupOf U) (o.preimage continuous_subtype_val) (map_mem_canonicalSubgroup { (subgroupOfEquivOfLe l).symm with
    continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ } y m), rfl⟩
theorem canonicalSubgroup_le_map (o : IsOpen (O : Set G)) (l : DetectingSubgroupsIntersection p G ≤ O) : DetectingSubgroupsIntersection p G ≤ (DetectingSubgroupsIntersection p O).map O.subtype := by
  refine le_trans (fun y m => mem_map.2 ⟨⟨y, normal_le_normalCore.2 l m⟩, mem_sInf.2 fun W h => ?_, rfl⟩) (kq_mo (isOpen_normalCore₃ o) O.normalCore_le)
  have := profinite_of_isClosed₃ (isClosed_of_isOpen _ (isOpen_normalCore₃ o))
  have := canonicalSubgroup_map_subtype_normal (p := p) (U := O.normalCore)
  have w := isOpen_normalCore₃ (O := W.map O.normalCore.subtype) ((isOpen_normalCore₃ o).isOpenMap_subtype_val _ h.2.1)
  exact (mem_map_iff_mem (subtype_injective _)).1 (normalCore_le _ (mem_sInf.1 m _ ⟨inferInstance, (canonicalSubgroup_sl (isOpen_normalCore₃ o) (normal_le_normalCore.2 l)).trans w
    (canonicalSubgroup_sl (w.preimage continuous_subtype_val) (map_le_iff_le_comap.1 (normal_le_normalCore.2 (map_mono (sInf_le h)))))⟩))
omit [MeasureValuedCocycles.Pf G] in
theorem k0_holds : K0 := fun _ _ _ _ _ _ _ _ _ U l o => le_antisymm (canonicalSubgroup_le_subgroupOf o) fun _ m => (mem_map_iff_mem U.subtype_injective).1 (canonicalSubgroup_le_map o l m)
variable [hp : Fact p.Prime] (pr : ProP p G) (de : Dense (Subgroup.closure (s : Set G) : Set G))
include pr de
theorem canonicalSubgroup_le_ker_iff_universalNorm {f : G →* Multiplicative (ZMod p)} (c : Continuous f) : DetectingSubgroupsIntersection p G ≤ f.ker ↔ IsUniversalNormHom ⊥ f :=
  ⟨fun l => (a3_holds p G s pr de _ inferInstance (canonicalSubgroup_sl ((isOpen_discrete {1}).preimage c) l)).1 f rfl, fun u => sInf_le ⟨inferInstance, a1_holds p G s pr de f u c⟩⟩
theorem freeQuotient_canonicalSubgroup : IsFreeProPQuotient p (DetectingSubgroupsIntersection p G) := fr_core pr de fun c z a b => by
  let W : Subgroup G := ⟨⟨⟨{w | ∀ g h, c (g * w) h = c g h ∧ c g (h * w) = c g h}, fun m n g h => by simp only [← mul_assoc, n _ _, m _ _, and_self]⟩, by simp⟩,
    fun {w} m g h => ⟨by rw [← (m _ h).1, inv_mul_cancel_right], by rw [← (m g _).2, inv_mul_cancel_right]⟩⟩
  have o : IsOpen (W : Set G) := by
    convert (isLocallyConstant_of_uncurry (f := fun w (x : G × G) => (c (x.1 * w) x.2, c x.1 (x.2 * w))) ((z.1.comp_continuous ((continuous_snd.fst.mul continuous_fst).prodMk continuous_snd.snd)).prodMk
      (z.1.comp_continuous (continuous_snd.fst.prodMk (continuous_snd.snd.mul continuous_fst))))).isOpen_fiber fun x => (c x.1 x.2, c x.1 x.2) using 1
    ext w; simp only [Set.mem_setOf_eq, funext_iff, Prod.forall, Prod.mk.injEq]; rfl
  have l : DetectingSubgroupsIntersection p G ≤ W.normalCore := normal_le_normalCore.2 fun w m g h => ⟨congrFun (a g w m) h, b g h w m⟩
  obtain ⟨u, χ, du, un, e⟩ := (a3_holds p G s pr de _ inferInstance (canonicalSubgroup_sl (isOpen_normalCore₃ o) l)).2 c z (fun g w m => funext fun h => (W.normalCore_le m g h).1) fun g h w m => (W.normalCore_le m g h).2
  obtain ⟨lu, cu⟩ := isCoboundaryOn_top_iff.1 du
  refine ⟨u, fun g w m => ?_, du⟩
  obtain ⟨y, n, rfl⟩ := canonicalSubgroup_le_map (isOpen_normalCore₃ o) l m
  have : χ y = 1 := mem_sInf.1 n χ.ker ⟨inferInstance, property_of_open_subgroup a1_holds pr de (isOpen_normalCore₃ o) χ un ((funext fun y => eq_sub_of_add_eq' (e y).symm : (fun y => (χ y).toAdd) = _) ▸ (lu.continuous.comp continuous_subtype_val).sub continuous_const :
    Continuous fun y => (χ y).toAdd)⟩
  have q := (cu g 1).symm.trans ((b g 1 _ m).symm.trans (cu g _))
  simpa [e y, this, eq_sub_iff_add_eq, add_comm] using q
theorem exists_padicInt_lift_of_zmod_character {K : Subgroup G} [K.Normal] (k : IsClosed (K : Set G)) (f : IsFreeProPQuotient p K) : IsFreeProPQuotient p (⊥ : Subgroup (G ⧸ K)) ∧ ∀ χ : G →* Multiplicative (ZMod p), Continuous χ → K ≤ χ.ker →
    ∃ t : G →* Multiplicative ℤ_[p], Continuous t ∧ K ≤ t.ker ∧ ∀ g, toZMod (t g).toAdd = (χ g).toAdd := by
  have q := QuotientGroup.isQuotientMap_mk K
  have F : IsFreeProPQuotient p (⊥ : Subgroup (G ⧸ K)) := f.imp fun n ⟨x, h⟩ => ⟨fun i => x i, fun P _ _ g α => by
    obtain ⟨t, ⟨a, b, c⟩, u⟩ := h P g α
    exact ⟨QuotientGroup.lift K t b, ⟨fun s => q.isOpen_preimage.1 (a s), bot_le, c⟩, fun t' o => QuotientGroup.monoidHom_ext _ (u _ ⟨o.1.comp_continuous q.continuous, fun y m => by simp [(QuotientGroup.eq_one_iff y).2 m], o.2.2⟩)⟩⟩
  refine ⟨F, fun χ c l => ?_⟩
  obtain ⟨n, x, dx, -, -, h, -⟩ := proPGroup_quo fz_holds pr de K k F
  have := profinite_quo K k
  obtain ⟨t, ct, e⟩ := h fun i => ofAdd (QuotientGroup.lift K χ l (x i)).toAdd.val
  have lz : IsLocallyConstant (toZMod (p := p)) := (IsLocallyConstant.iff_eventually_eq _).2 fun x => mem_of_superset (Metric.ball_mem_nhds x one_pos) fun y m => (RingHom.sub_mem_ker_iff _).1 (by
    rw [ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits, ← dist_eq_norm]; exact m)
  have := hom_ext_of_dense_closure dx (t := (AddMonoidHom.toMultiplicative toZMod.toAddMonoidHom).comp t) (t' := QuotientGroup.lift K χ l) (lz.comp_continuous ct) ((IsLocallyConstant.iff_continuous _).2 (q.continuous_iff.2 c)) (by
    rintro _ ⟨i, rfl⟩; exact (congrArg (toZMod ·.toAdd) (congrFun e i)).trans (by simp; rfl))
  exact ⟨t.comp (QuotientGroup.mk' K), ct.comp q.continuous, fun y m => by simp [(QuotientGroup.eq_one_iff y).2 m], fun g => DFunLike.congr_fun this (g : G ⧸ K)⟩
omit pr in
theorem isSumOverFiniteGSet_of_toZModPow {S : Type} [MulAction G S] [Finite S] {f : G → ℤ_[p]} (h : ∀ j, ∃ f', IsSumOverFiniteGSet S f' ∧ ∀ g, toZModPow j (f g) = toZModPow j (f' g)) : IsSumOverFiniteGSet S f := by
  have := Fintype.ofFinite S
  choose f' a b using h
  choose Y c d using a
  obtain ⟨y, hy, k⟩ := gc_lim de atTop Y fun j => .of_forall fun i => ⟨fun q => (isLocallyConstant_toZModPow₇ j).continuous.comp ((c i).1 q), fun g l q => by simp only [(c i).2, map_add]⟩
  refine ⟨y, hy, fun g => ext_of_toZModPow.1 fun j => ?_⟩
  obtain ⟨i, o, l⟩ := ((k j).and_eventually (eventually_ge_atTop j)).exists
  rw [← cast_toZModPow j i l, b, cast_toZModPow j i l, d]; simp only [finsum_eq_sum_of_fintype, map_sum, o]
omit pr de hp
variable [AddCommGroup A] [TopologicalSpace A] [ContinuousAdd A] (o : IsOpen (O : Set G)) {N : Subgroup O} (n : IsOpen (N : Set O)) [O.FiniteIndex]
include o n
theorem gc_fib {y : G → G ⧸ N.map O.subtype → A} (h : IsCoinducedCocycle y) : ∃ (m : O →* Multiplicative A) (z : O → O ⧸ N → A), Continuous m ∧ (∀ g, ∑ᶠ q, y g q = (m.transfer g).toAdd) ∧ IsCoinducedCocycle z ∧ (∀ g, (m g).toAdd = ∑ᶠ r, z g r) ∧ ∀ g, z g (1 : O) = y g (1 : G) := by
  classical
  have := profinite_of_isClosed₃ (isClosed_of_isOpen O o)
  have := (N.map O.subtype).quotient_finite_of_isOpen (o.isOpenMap_subtype_val _ n)
  have := N.quotient_finite_of_isOpen n
  have := Fintype.ofFinite (G ⧸ N.map O.subtype)
  have := Fintype.ofFinite (O ⧸ N)
  have := Fintype.ofFinite (G ⧸ O)
  let φ := quotientMapOfLE (map_subtype_le N)
  let ι : O ⧸ N → G ⧸ N.map O.subtype := Quotient.map' Subtype.val fun x y m => QuotientGroup.leftRel_apply.2 ⟨_, QuotientGroup.leftRel_apply.1 m, rfl⟩
  have w : IsCoinducedCocycle fun g r => ∑ q with φ q = r, y g q := ⟨fun r => continuous_finsetSum _ fun q _ => h.1 q, fun g l r => by
    simp only [h.2, Finset.sum_add_distrib, add_right_inj]
    exact Finset.sum_equiv (toPerm g⁻¹) (QuotientGroup.mk_surjective.forall.2 fun x => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (smul_left_cancel_iff g⁻¹).symm) fun _ _ => rfl⟩
  obtain ⟨m, c, e⟩ := w.hom (O := O) (s := (1 : G)) fun a m => by simpa using m
  refine ⟨m, fun g r => y g (ι r), c, fun g => by rw [w.tr e, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_fiberwise], ⟨fun r => (h.1 _).comp continuous_subtype_val,
    fun g k => QuotientGroup.mk_surjective.forall.2 fun x => h.2 g k _⟩, fun g => ?_, fun _ => rfl⟩
  rw [e, finsum_eq_sum_of_fintype]
  exact (Finset.sum_bij (fun r _ => ι r) (QuotientGroup.mk_surjective.forall.2 fun x _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, (QuotientGroup.eq (s := O) (a := x) (b := 1)).2 (by simp)⟩)
    (QuotientGroup.mk_surjective.forall.2 fun x _ => QuotientGroup.mk_surjective.forall.2 fun x' _ o => QuotientGroup.eq.2 ((mem_map_iff_mem O.subtype_injective).1 (QuotientGroup.eq.1 o)))
    (QuotientGroup.mk_surjective.forall.2 fun x m => ⟨(⟨x, by simpa using (QuotientGroup.eq (s := O) (a := x) (b := 1)).1 (Finset.mem_filter.1 m).2⟩ : O), Finset.mem_univ _, rfl⟩) fun _ _ => rfl).symm
theorem isSumOverFiniteGSet_transfer {m : O →* Multiplicative A} (h : IsSumOverFiniteGSet (O ⧸ N) fun g => (m g).toAdd) : IsSumOverFiniteGSet (G ⧸ N.map O.subtype) fun g => (m.transfer g).toAdd := by
  have := profinite_of_isClosed₃ (isClosed_of_isOpen O o)
  have := finiteIndex_of_isOpen_subgroup n
  obtain ⟨k, c, rfl⟩ := (isSumOverFiniteGSet_iff_transfer n).1 h
  let f : N.map O.subtype →* N := (inclusion (map_subtype_le N)).codRestrict N fun x => (mem_map_iff_mem O.subtype_injective).1 x.2
  obtain ⟨a, b⟩ := gc_of (o.isOpenMap_subtype_val _ n) (m := k.comp f) (c.comp ((continuous_subtype_val.subtype_mk _).subtype_mk _)) ⟨Quotient.out, Quotient.out_eq⟩
  obtain ⟨m, z, -, e, hz, e', e1⟩ := gc_fib o n a
  rw [show k.transfer = m from MonoidHom.ext fun g => toAdd.injective ((hz.tr (fun x => by rw [e1]; exact b ⟨x.1.1, x.1, x.2, rfl⟩) g).trans (e' g).symm)]
  exact ⟨_, a, fun g => (e g).symm⟩
omit n in
include hp pr de in
theorem exists_transfer_killing_canonicalSubgroup {t : G →* Multiplicative A} (u : IsUniversalNormHom ⊥ t) (π : A →+ ZMod p) (cπ : Continuous π) : ∃ m : O →* Multiplicative A, Continuous m ∧ t = m.transfer ∧ ∀ y ∈ DetectingSubgroupsIntersection p O, π (m y).toAdd = 0 := by
  have := profinite_of_isClosed₃ (isClosed_of_isOpen O o)
  obtain ⟨r, dr⟩ := fg_sub de o
  have : Finite {χ : O →* Multiplicative (ZMod p) // Continuous χ} := .of_injective (fun χ (x : r) => χ.1 x) fun a b e => Subtype.ext (hom_ext_of_dense_closure dr ((IsLocallyConstant.iff_continuous _).2 a.2) ((IsLocallyConstant.iff_continuous _).2 b.2) fun x m => congrFun e ⟨x, m⟩)
  obtain ⟨χ, k⟩ := exists_forall_open_of_forall_open_exists (P := fun (χ : {χ : O →* Multiplicative (ZMod p) // Continuous χ}) (N : Subgroup O) => IsSumOverFiniteGSet (O ⧸ N) (fun g => (χ.1 g).toAdd) ∧ ∃ m : O →* Multiplicative A, Continuous m ∧ t = m.transfer ∧ ∀ y, π (m y).toAdd = (χ.1 y).toAdd)
    (fun _ _ _ o l t => ⟨t.1.le o l, t.2⟩) fun N n => by
      obtain ⟨y, hy, e⟩ := universalNorm_bot_iff.1 u (N.map O.subtype) (o.isOpenMap_subtype_val _ n)
      obtain ⟨m, z, c, a, hz, b, -⟩ := gc_fib o n hy
      have := N.quotient_finite_of_isOpen n
      exact ⟨⟨(AddMonoidHom.toMultiplicative π).comp m, cπ.comp c⟩, ⟨fun g r => π (z g r), ⟨fun r => cπ.comp (hz.1 r), fun g l r => by simp only [hz.2, map_add]⟩, fun g => (congrArg π (b g)).trans (π.map_finsum (Set.toFinite _))⟩,
        m, c, MonoidHom.ext fun g => toAdd.injective ((e g).trans (a g)), fun _ => rfl⟩
  exact (k ⊤ isOpen_univ).2.imp fun m h => ⟨h.1, h.2.1, fun y q => (h.2.2 y).trans ((canonicalSubgroup_le_ker_iff_universalNorm (pro_sub pr O) dr χ.2).2 (universalNorm_bot_iff.2 fun N n => (k N n).1) q)⟩
end ProPGrothendieck.SO.V
namespace ProPGrothendieck.SO.V
theorem q1_holds : Q1 := fun _ _ _ _ _ _ _ pr de => ⟨isClosed_canonicalSubgroup, normality_property, freeQuotient_canonicalSubgroup pr de, fun _ => canonicalSubgroup_le_ker_iff_universalNorm pr de, fun _ => canonicalSubgroup_le_subgroupOf, fun _ _ _ => map_mem_canonicalSubgroup⟩
end ProPGrothendieck.SO.V
