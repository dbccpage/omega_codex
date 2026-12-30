import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra

noncomputable section

namespace ArtinSoluble

open IsLocalRing

variable {p : ℕ} {ι A B C G H : Type} [CommRing A] [CommRing B] [CommRing C] [CommGroup G] [TopologicalSpace G]
  [CommGroup H] [TopologicalSpace H]


theorem IsFiniteZpModule.exists_openSubgroup [IsFiniteZpModule p G] {s : Set G} (hs : s ∈ nhds (1 : G)) :
    ∃ U : OpenSubgroup G, (U : Set G) ⊆ s := by
  obtain ⟨t, hts, ht, h1⟩ := mem_nhds_iff.1 hs
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ht h1
  exact ⟨U.toOpenSubgroup, fun x hx => hts (hU hx)⟩

theorem IsFiniteZpModule.eq_one [IsFiniteZpModule p G] {g : G} (h : ∀ U : OpenSubgroup G, g ∈ U) : g = 1 := by
  by_contra hg
  obtain ⟨U, hU⟩ := IsFiniteZpModule.exists_openSubgroup (compl_singleton_mem_nhds (Ne.symm hg))
  exact hU (h U) rfl

theorem IsFiniteZpModule.isPGroup [IsFiniteZpModule p G] (U : OpenSubgroup G) : IsPGroup p (G ⧸ U.toSubgroup) := fun g =>
  QuotientGroup.induction_on g fun g => (IsFiniteZpModule.pow_mem U g).imp fun _ h => (QuotientGroup.eq_one_iff _).2 h

theorem IsFiniteZpModule.exists_pow_mem [IsFiniteZpModule p G] (U : OpenSubgroup G) : ∃ n : ℕ, ∀ g : G, g ^ p ^ n ∈ U := by
  have : Fact p.Prime := ⟨IsFiniteZpModule.prime G⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 (IsFiniteZpModule.isPGroup U)
  exact ⟨n, fun g => hn ▸ U.toSubgroup.pow_index_mem g⟩

theorem IsFiniteZpModule.isOpenMap [IsFiniteZpModule p G] [T2Space H] (φ : G →ₜ* H) (h : Function.Surjective φ) : IsOpenMap φ :=
  (MonoidHom.isOpenQuotientMap_of_isQuotientMap (φ := φ)
    ((map_continuous φ).isClosedMap.isQuotientMap (map_continuous φ) h)).isOpenMap

theorem IsFiniteZpModule.of_surjective [IsFiniteZpModule p G] [IsTopologicalGroup H] [T2Space H] (φ : G →ₜ* H)
    (h : Function.Surjective φ) : IsFiniteZpModule p H := by
  classical
  refine ⟨IsFiniteZpModule.prime G, ‹_›, h.compactSpace (map_continuous φ), ?_, fun U x => ?_, ?_⟩
  · have : NonarchimedeanGroup H := ⟨fun s hs => by
      obtain ⟨U, hU⟩ := IsFiniteZpModule.exists_openSubgroup ((map_continuous φ).tendsto' 1 1 (map_one φ) hs)
      exact ⟨⟨U.toSubgroup.map φ.toMonoidHom, IsFiniteZpModule.isOpenMap φ h _ U.isOpen⟩, Set.image_subset_iff.2 hU⟩⟩
    infer_instance
  · obtain ⟨g, rfl⟩ := h x
    obtain ⟨V, hV⟩ := Iwasawa.exists_level φ U
    exact (IsFiniteZpModule.pow_mem V g).imp fun n hn => by simpa using hV _ hn
  · obtain ⟨s, hs⟩ := IsFiniteZpModule.fg (G := G)
    refine ⟨s.image φ.toMonoidHom, ?_⟩
    rw [Finset.coe_image, ← MonoidHom.map_closure]
    exact h.denseRange.dense_image (map_continuous φ) hs

theorem IsFiniteZpModule.of_equiv [IsFiniteZpModule p H] (e : G ≃ₜ* H) : IsFiniteZpModule p G :=
  have : IsTopologicalGroup G := Topology.IsInducing.topologicalGroup e e.toHomeomorph.isInducing
  have : T2Space G := e.toHomeomorph.symm.t2Space
  .of_surjective (e.symm : H →ₜ* G) e.symm.surjective

theorem IsFiniteZpModule.of_isPGroup [Fact p.Prime] [Finite G] [DiscreteTopology G] (h : IsPGroup p G) : IsFiniteZpModule p G := by
  have := Fintype.ofFinite G
  exact ⟨Fact.out, inferInstance, inferInstance, inferInstance,
    fun U g => (h g).imp fun n (hn : g ^ p ^ n = 1) => by rw [hn]; exact one_mem U, Finset.univ, by simp⟩

instance IsFiniteZpModule.quotient [IsFiniteZpModule p G] (N : Subgroup G) [IsClosed (N : Set G)] : IsFiniteZpModule p (G ⧸ N) :=
  .of_surjective ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩ (QuotientGroup.mk'_surjective N)

instance IsFiniteZpModule.prod [IsFiniteZpModule p G] [IsFiniteZpModule p H] : IsFiniteZpModule p (G × H) := by
  classical
  refine ⟨IsFiniteZpModule.prime G, inferInstance, inferInstance, inferInstance, fun U x => ?_, ?_⟩
  · obtain ⟨V, hV⟩ := Iwasawa.exists_level (.inl G H) U
    obtain ⟨W, hW⟩ := Iwasawa.exists_level (.inr G H) U
    obtain ⟨a, ha⟩ := IsFiniteZpModule.pow_mem V x.1
    obtain ⟨b, hb⟩ := IsFiniteZpModule.pow_mem W x.2
    refine ⟨a + b, ?_⟩
    convert mul_mem (hV _ (_root_.pow_mem ha (p ^ b))) (hW _ (_root_.pow_mem hb (p ^ a))) using 1
    ext <;> simp [pow_add, ← pow_mul, mul_comm]
  · obtain ⟨s, hs⟩ := IsFiniteZpModule.fg (G := G)
    obtain ⟨t, ht⟩ := IsFiniteZpModule.fg (G := H)
    refine ⟨insert 1 s ×ˢ insert 1 t, ?_⟩
    rw [Finset.coe_product, Subgroup.closure_prod (by simp) (by simp)]
    simp only [Finset.coe_insert, Subgroup.closure_insert_one]
    exact hs.prod ht

instance IsFiniteZpModule.pi [Fact p.Prime] [Finite ι] : IsFiniteZpModule p (Multiplicative (ι → ℤ_[p])) := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨Fact.out, inferInstance, inferInstanceAs (CompactSpace (ι → ℤ_[p])),
    inferInstanceAs (TotallyDisconnectedSpace (ι → ℤ_[p])), fun U g => ?_,
    Finset.univ.image fun i => .ofAdd (Pi.single i 1), ?_⟩
  · have h0 : Filter.Tendsto (fun n : ℕ => (p : ℤ_[p]) ^ n) .atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((PadicInt.norm_lt_one_iff_dvd _).2 dvd_rfl)
    have h1 := (continuous_ofAdd.tendsto _).comp (h0.smul_const g.toAdd)
    rw [zero_smul] at h1
    obtain ⟨n, hn⟩ := (h1.eventually_mem U.mem_nhds_one).exists
    rw [Function.comp_apply, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at hn
    exact ⟨n, hn⟩
  · have : DenseRange fun n : ι → ℕ => Multiplicative.ofAdd fun i => (n i : ℤ_[p]) :=
      DenseRange.piMap fun _ : ι => PadicInt.denseRange_natCast (p := p)
    refine Dense.mono ?_ this
    rintro _ ⟨n, rfl⟩
    have : (fun i => (n i : ℤ_[p])) = ∑ i, n i • (Pi.single i 1 : ι → ℤ_[p]) := by
      ext j; simp [Pi.single_apply]
    simp only [this, ofAdd_sum, ofAdd_nsmul]
    exact Subgroup.prod_mem _ fun i _ => Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _

def IsFiniteZpModule.coord [Fact p.Prime] (i : ι) : Multiplicative (ι → ℤ_[p]) →ₜ* Multiplicative ℤ_[p] where
  toFun x := .ofAdd (x.toAdd i)
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_apply (A := fun _ : ι => ℤ_[p]) i

@[simp] theorem IsFiniteZpModule.coord_apply [Fact p.Prime] (i : ι) (x : Multiplicative (ι → ℤ_[p])) :
    IsFiniteZpModule.coord i x = .ofAdd (x.toAdd i) := rfl

instance IsFiniteZpModule.padicInt [Fact p.Prime] : IsFiniteZpModule p (Multiplicative ℤ_[p]) :=
  .of_surjective (IsFiniteZpModule.coord ()) fun x => ⟨.ofAdd fun _ => x.toAdd, rfl⟩

theorem IsFiniteZpModule.isClopen_dvd [Fact p.Prime] (n : ℕ) : IsClopen {x : ℤ_[p] | (p : ℤ_[p]) ^ n ∣ x} := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  convert IsUltrametricDist.isClopen_closedBall (0 : ℤ_[p]) (zpow_pos hp (-n)).ne' using 1
  ext x
  rw [mem_closedBall_zero_iff, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]; rfl

theorem IsFiniteZpModule.exists_zpow [Fact p.Prime] [IsFiniteZpModule p G] (g : G) :
    ∃ f : Multiplicative ℤ_[p] →ₜ* G, f (.ofAdd 1) = g := by
  let Z := (Subgroup.zpowers ((.ofAdd 1, g) : Multiplicative ℤ_[p] × G)).topologicalClosure
  have : CompactSpace Z := isCompact_iff_compactSpace.1 (Subgroup.isClosed_topologicalClosure _).isCompact
  let q : Z →* Multiplicative ℤ_[p] := (MonoidHom.fst _ _).comp Z.subtype
  have hq : Continuous q := continuous_fst.comp continuous_subtype_val
  let z : Z := ⟨_, Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)⟩
  have hz : q z = .ofAdd 1 := rfl
  have hb : Function.Bijective q := by
    refine ⟨(injective_iff_map_eq_one q).2 fun x hx => Subtype.ext (Prod.ext hx (IsFiniteZpModule.eq_one fun U => ?_)), fun a => ?_⟩
    · obtain ⟨n, hn⟩ := IsFiniteZpModule.pow_mem U g
      have hc : IsClosed {y : Multiplicative ℤ_[p] × G | (p : ℤ_[p]) ^ n ∣ y.1.toAdd → y.2 ∈ U} :=
        isClosed_imp ((IsFiniteZpModule.isClopen_dvd n).isOpen.preimage (continuous_toAdd.comp continuous_fst))
          (U.isClosed.preimage continuous_snd)
      refine closure_minimal ?_ hc x.2 (by rw [show x.1.1 = 1 from hx]; exact dvd_zero _)
      rintro _ ⟨k, rfl⟩ hk
      obtain ⟨m, rfl⟩ : (p : ℤ) ^ n ∣ k := (PadicInt.pow_p_dvd_int_iff n k).1 (by simpa using hk)
      change g ^ ((p : ℤ) ^ n * m) ∈ U
      rw [zpow_mul, ← Nat.cast_pow, zpow_natCast]
      exact zpow_mem hn m
    · refine (PadicInt.denseRange_natCast (p := p)).induction_on (p := fun a => Multiplicative.ofAdd a ∈ Set.range q) a.toAdd
        ((isCompact_range hq).isClosed.preimage continuous_ofAdd) fun n => ⟨z ^ n, ?_⟩
      rw [map_pow, hz, ← ofAdd_nsmul, nsmul_one]
  let e := MulEquiv.ofBijective q hb
  have he : Continuous e.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) hq
  exact ⟨⟨((MonoidHom.snd _ _).comp Z.subtype).comp e.symm.toMonoidHom,
    continuous_snd.comp (continuous_subtype_val.comp he)⟩, congrArg (·.1.2) (e.symm_apply_apply z)⟩

theorem IsFiniteZpModule.exists_lift [Fact p.Prime] [IsFiniteZpModule p G] [Finite ι] [DecidableEq ι] (g : ι → G) :
    ∃ f : Multiplicative (ι → ℤ_[p]) →ₜ* G, ∀ i, f (.ofAdd (Pi.single i 1)) = g i := by
  have := Fintype.ofFinite ι
  choose f hf using fun i => IsFiniteZpModule.exists_zpow (p := p) (g i)
  refine ⟨⟨MonoidHom.mk' (fun x => ∏ i, f i (IsFiniteZpModule.coord i x)) fun x y => by
    simp only [map_mul, Finset.prod_mul_distrib], ?_⟩, fun i => ?_⟩
  · change Continuous fun x => ∏ i, f i (IsFiniteZpModule.coord i x)
    fun_prop
  · change ∏ j, f j (IsFiniteZpModule.coord j _) = _
    rw [Finset.prod_eq_single i] <;> simp +contextual [hf]

theorem IsFiniteZpModule.pi_ext [Fact p.Prime] [T2Space G] [Finite ι] [DecidableEq ι] {f f' : Multiplicative (ι → ℤ_[p]) →ₜ* G}
    (h : ∀ i, f (.ofAdd (Pi.single i 1)) = f' (.ofAdd (Pi.single i 1))) : f = f' := by
  have := Fintype.ofFinite ι
  have hd : DenseRange fun n : ι → ℕ => Multiplicative.ofAdd fun i => (n i : ℤ_[p]) :=
    DenseRange.piMap fun _ : ι => PadicInt.denseRange_natCast (p := p)
  refine DFunLike.coe_injective (hd.equalizer (map_continuous f) (map_continuous f') (funext fun n => ?_))
  have : (fun i => (n i : ℤ_[p])) = ∑ i, n i • (Pi.single i 1 : ι → ℤ_[p]) := by
    ext j; simp [Pi.single_apply]
  simp only [Function.comp_apply, this, ofAdd_sum, ofAdd_nsmul, map_prod, map_pow, h]

theorem IsFiniteZpModule.apply_mem [Fact p.Prime] [IsTopologicalGroup G] [Finite ι] [DecidableEq ι]
    (f : Multiplicative (ι → ℤ_[p]) →ₜ* G) (N : Subgroup G) (hN : IsClosed (N : Set G))
    (h : ∀ i, f (.ofAdd (Pi.single i 1)) ∈ N) (x) : f x ∈ N :=
  (QuotientGroup.eq_one_iff _).1 (DFunLike.congr_fun (IsFiniteZpModule.pi_ext (f' := 1)
    (f := ContinuousMonoidHom.comp ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩ f)
    fun i => (QuotientGroup.eq_one_iff _).2 (h i)) x)

variable (G) in
theorem IsFiniteZpModule.exists_surjective [Fact p.Prime] [IsFiniteZpModule p G] :
    ∃ (ι : Type) (_ : Fintype ι) (f : Multiplicative (ι → ℤ_[p]) →ₜ* G), Function.Surjective f := by
  classical
  obtain ⟨s, hs⟩ := IsFiniteZpModule.fg (G := G)
  obtain ⟨f, hf⟩ := IsFiniteZpModule.exists_lift (p := p) (fun g : s => (g : G))
  have : Subgroup.closure (s : Set G) ≤ f.toMonoidHom.range := (Subgroup.closure_le _).2 fun g hg => ⟨_, hf ⟨g, hg⟩⟩
  exact ⟨s, inferInstance, f, fun g =>
    closure_minimal (t := Set.range f) this (isCompact_range (map_continuous f)).isClosed (hs g)⟩

variable (G) in
theorem IsFiniteZpModule.isOpen_range_pow [IsFiniteZpModule p G] (n : ℕ) : IsOpen ((powMonoidHom (p ^ n) : G →* G).range : Set G) := by
  have : Fact p.Prime := ⟨IsFiniteZpModule.prime G⟩
  obtain ⟨ι, _, f, hf⟩ := IsFiniteZpModule.exists_surjective (p := p) G
  have h : IsOpen (⋂ i, {x : Multiplicative (ι → ℤ_[p]) | (p : ℤ_[p]) ^ n ∣ x.toAdd i}) :=
    isOpen_iInter_of_finite fun i => (IsFiniteZpModule.isClopen_dvd n).isOpen.preimage (map_continuous (IsFiniteZpModule.coord (p := p) i))
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset
    ((IsFiniteZpModule.isOpenMap f hf _ h).mem_nhds ⟨1, by simp, map_one f⟩) ?_)
  rintro _ ⟨x, hx, rfl⟩
  choose y hy using fun i => (Set.mem_iInter.1 hx i : (p : ℤ_[p]) ^ n ∣ x.toAdd i)
  refine ⟨f (.ofAdd y), (map_pow f _ _).symm.trans (congrArg f (Multiplicative.toAdd.injective ?_))⟩
  ext i; simp [hy]

theorem IsFiniteZpModule.continuous [IsFiniteZpModule p G] [IsFiniteZpModule p H] (f : G →* H) : Continuous f := by
  refine continuous_of_continuousAt_one f fun s hs => ?_
  rw [map_one] at hs
  obtain ⟨U, hU⟩ := IsFiniteZpModule.exists_openSubgroup hs
  obtain ⟨n, hn⟩ := IsFiniteZpModule.exists_pow_mem U
  refine Filter.mem_map.2 (Filter.mem_of_superset ((IsFiniteZpModule.isOpen_range_pow G n).mem_nhds (Subgroup.one_mem _)) ?_)
  rintro _ ⟨g, rfl⟩
  exact hU (by simpa using hn (f g))

theorem IsFiniteZpModule.exists_submodule [Fact p.Prime] (f : Multiplicative (ι → ℤ_[p]) →ₜ* G) (N : Subgroup G)
    (hN : IsClosed (N : Set G)) : ∃ M : Submodule ℤ_[p] (ι → ℤ_[p]), ∀ x, x ∈ M ↔ f (.ofAdd x) ∈ N := by
  refine ⟨{ carrier := {x | f (.ofAdd x) ∈ N}, add_mem' := fun ha hb => ?_, zero_mem' := by simp, smul_mem' := fun a x hx => ?_ },
    fun _ => Iff.rfl⟩
  · simpa using N.mul_mem ha hb
  · refine (PadicInt.denseRange_natCast (p := p)).induction_on (p := fun a => f (.ofAdd (a • x)) ∈ N) a
      (hN.preimage ((map_continuous f).comp (continuous_ofAdd.comp (continuous_id.smul continuous_const)))) fun n => ?_
    rw [Nat.cast_smul_eq_nsmul, ofAdd_nsmul, map_pow]
    exact N.pow_mem hx n

theorem IsFiniteZpModule.exists_finset [IsFiniteZpModule p G] (s : Set G) :
    ∃ t : Finset G, (t : Set G) ⊆ s ∧ s ⊆ (Subgroup.closure (t : Set G)).topologicalClosure := by
  classical
  have : Fact p.Prime := ⟨IsFiniteZpModule.prime G⟩
  obtain ⟨ι, _, f, hf⟩ := IsFiniteZpModule.exists_surjective (p := p) G
  obtain ⟨t, ht, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℤ_[p]) {x : ι → ℤ_[p] | f (.ofAdd x) ∈ s}).1
    (IsNoetherian.noetherian _)
  refine ⟨t.image fun x => f (.ofAdd x), by rw [Finset.coe_image]; exact Set.image_subset_iff.2 ht, fun g hg => ?_⟩
  obtain ⟨x, rfl⟩ := hf g
  obtain ⟨M, hM⟩ := IsFiniteZpModule.exists_submodule f _
    (Subgroup.closure ((t.image fun x => f (.ofAdd x) : Finset G) : Set G)).isClosed_topologicalClosure
  have : Submodule.span ℤ_[p] (t : Set (ι → ℤ_[p])) ≤ M := Submodule.span_le.2 fun y hy =>
    (hM y).2 (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Finset.mem_image_of_mem _ hy)))
  exact (hM x.toAdd).1 (this (he ▸ Submodule.subset_span hg))

theorem IsFiniteZpModule.subgroup [IsFiniteZpModule p G] (N : Subgroup G) (h : IsClosed (N : Set G)) : IsFiniteZpModule p N := by
  classical
  have : Fact p.Prime := ⟨IsFiniteZpModule.prime G⟩
  obtain ⟨t, ht, hN⟩ := IsFiniteZpModule.exists_finset (N : Set G)
  obtain ⟨f, hf⟩ := IsFiniteZpModule.exists_lift (p := p) (fun g : t => (g : G))
  have hm := IsFiniteZpModule.apply_mem f N h fun i => hf i ▸ ht i.2
  have : Subgroup.closure (t : Set G) ≤ f.toMonoidHom.range := (Subgroup.closure_le _).2 fun g hg => ⟨_, hf ⟨g, hg⟩⟩
  refine .of_surjective ⟨f.toMonoidHom.codRestrict N hm, (map_continuous f).subtype_mk hm⟩ fun g => ?_
  obtain ⟨x, hx⟩ := closure_minimal (t := Set.range f) this (isCompact_range (map_continuous f)).isClosed (hN g.2)
  exact ⟨x, Subtype.ext hx⟩

theorem IsFiniteZpModule.exists_split [IsTopologicalGroup G] (q : G →ₜ* H) (s : H →ₜ* G) (hs : ∀ x, q (s x) = x) (N : Subgroup G)
    (hN : ∀ g, g ∈ N ↔ q g = 1) : ∃ e : G ≃ₜ* N × H, ∀ x, e.symm x = x.1 * s x.2 :=
  ⟨{ toFun := fun g => (⟨g / s (q g), by simp [hN, hs]⟩, q g)
     invFun := fun x => x.1 * s x.2
     left_inv := fun g => by simp
     right_inv := fun x => by ext <;> simp [hs, (hN _).1 x.1.2]
     map_mul' := fun x y => by ext <;> simp [mul_div_mul_comm]
     continuous_toFun := by fun_prop
     continuous_invFun := by fun_prop }, fun _ => rfl⟩

variable (G) in
theorem IsFiniteZpModule.exists_torus [Fact p.Prime] [IsFiniteZpModule p G] :
    ∃ (n : ℕ) (q : G →ₜ* Multiplicative (Fin n → ℤ_[p])) (s : Multiplicative (Fin n → ℤ_[p]) →ₜ* G),
      (∀ x, q (s x) = x) ∧ ∀ g, IsOfFinOrder g ↔ q g = 1 := by
  obtain ⟨ι, _, f, hf⟩ := IsFiniteZpModule.exists_surjective (p := p) G
  obtain ⟨M, hM⟩ := IsFiniteZpModule.exists_submodule f ⊥ (by simp)
  obtain ⟨n, L, hL, hker⟩ : ∃ (n : ℕ) (L : (ι → ℤ_[p]) →ₗ[ℤ_[p]] Fin n → ℤ_[p]), Function.Surjective L ∧
      ∀ x, L x = 0 ↔ M.mkQ x ∈ Submodule.torsion ℤ_[p] _ := by
    let T := Submodule.torsion ℤ_[p] ((ι → ℤ_[p]) ⧸ M)
    obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ_[p]) (M := _ ⧸ T)
    exact ⟨n, b.equivFun.toLinearMap ∘ₗ T.mkQ ∘ₗ M.mkQ, b.equivFun.surjective.comp (T.mkQ_surjective.comp M.mkQ_surjective),
      fun x => b.equivFun.map_eq_zero_iff.trans (Submodule.Quotient.mk_eq_zero T)⟩
  obtain ⟨q, hq⟩ : ∃ q : G →ₜ* Multiplicative (Fin n → ℤ_[p]), ∀ x, q (f x) = .ofAdd (L x.toAdd) := by
    refine ⟨⟨f.toMonoidHom.liftOfSurjective hf ⟨L.toAddMonoidHom.toMultiplicative, fun x hx => (hker x.toAdd).2 ?_⟩,
      IsFiniteZpModule.continuous _⟩, fun x => MonoidHom.liftOfRightInverse_comp_apply ..⟩
    rw [show M.mkQ x.toAdd = 0 from (Submodule.Quotient.mk_eq_zero M).2 ((hM _).2 hx)]
    exact zero_mem _
  choose y hy using fun i => hL (Pi.single i 1)
  obtain ⟨s, hs⟩ := IsFiniteZpModule.exists_lift (p := p) fun i => f (.ofAdd (y i))
  refine ⟨n, q, s, DFunLike.congr_fun (IsFiniteZpModule.pi_ext (f := q.comp s) (f' := .id _) fun i => by simp [hs, hq, hy]),
    fun g => ⟨fun h => (q.toMonoidHom.isOfFinOrder h).eq_one', fun h => ?_⟩⟩
  obtain ⟨x, rfl⟩ := hf g
  obtain ⟨⟨a, ha⟩, hax⟩ := (hker x.toAdd).1 ((hq x).symm.trans h)
  have h1 : a • x.toAdd ∈ M := (Submodule.Quotient.mk_eq_zero M).1 hax
  rw [PadicInt.unitCoeff_spec (nonZeroDivisors.ne_zero ha), mul_smul, M.smul_mem_iff_of_isUnit (Units.isUnit _), hM,
    ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ofAdd_nsmul, map_pow] at h1
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos (Fact.out : p.Prime).pos _, h1⟩

instance IsFiniteZpModule.isClosed_torsion [IsFiniteZpModule p G] : IsClosed (CommGroup.torsion G : Set G) := by
  have : Fact p.Prime := ⟨IsFiniteZpModule.prime G⟩
  obtain ⟨n, q, s, -, h⟩ := IsFiniteZpModule.exists_torus (p := p) G
  rw [show (CommGroup.torsion G : Set G) = q ⁻¹' {1} from Set.ext h]
  exact isClosed_singleton.preimage (map_continuous q)

instance IsFiniteZpModule.torsion [IsFiniteZpModule p G] : IsFiniteZpModule p (CommGroup.torsion G) := .subgroup _ inferInstance

instance IsFiniteZpModule.finite_torsion [IsFiniteZpModule p G] : Finite (CommGroup.torsion G) := by
  obtain ⟨t, ht, hN⟩ := IsFiniteZpModule.exists_finset (CommGroup.torsion G : Set G)
  have : Finite (Subgroup.closure (t : Set G)) := CommGroup.finite_of_fg_torsion _ fun g =>
    (Subgroup.subtype_injective _).isOfFinOrder_iff.1 ((Subgroup.closure_le _).2 ht g.2)
  have hf : (Subgroup.closure (t : Set G) : Set G).Finite := this
  exact hf.subset (hN.trans hf.isClosed.closure_subset)

theorem IsFiniteZpModule.exists_pow_eq_one [IsFiniteZpModule p G] {g : G} (h : IsOfFinOrder g) : ∃ n : ℕ, g ^ p ^ n = 1 :=
  (IsFiniteZpModule.pow_mem (G := CommGroup.torsion G) ⟨⊥, isOpen_discrete _⟩ ⟨g, h⟩).imp fun _ hn =>
    congrArg Subtype.val (Subgroup.mem_bot.1 hn)

variable (G) in
theorem IsFiniteZpModule.exists_equiv [Fact p.Prime] [IsFiniteZpModule p G] :
    ∃ (n : ℕ) (e : G ≃ₜ* CommGroup.torsion G × Multiplicative (Fin n → ℤ_[p])), ∀ t, e.symm (t, 1) = t := by
  obtain ⟨n, q, s, hs, h⟩ := IsFiniteZpModule.exists_torus (p := p) G
  obtain ⟨e, he⟩ := IsFiniteZpModule.exists_split q s hs (CommGroup.torsion G) h
  exact ⟨n, e, by simp [he]⟩

variable (G) in
theorem IsFiniteZpModule.exists_basis [Fact p.Prime] [IsFiniteZpModule p G] [IsMulTorsionFree G] :
    ∃ n : ℕ, Nonempty (G ≃ₜ* Multiplicative (Fin n → ℤ_[p])) := by
  obtain ⟨n, q, s, hs, h⟩ := IsFiniteZpModule.exists_torus (p := p) G
  have hq : Function.Injective q := (injective_iff_map_eq_one q).2 fun g hg => ((h g).2 hg).eq_one'
  exact ⟨n, ⟨⟨⟨⟨q, s, fun g => hq (hs _), hs⟩, map_mul q⟩, map_continuous q, map_continuous s⟩⟩⟩

theorem _root_.ArtinSoluble.IsFreeFamily.exists_equiv [Fact p.Prime] [Finite ι] [DecidableEq ι] [IsFiniteZpModule p G] {g : ι → G}
    (hg : IsFreeFamily p g) : ∃ (N : Subgroup G) (_ : IsFiniteZpModule p N) (e : G ≃ₜ* N × Multiplicative (ι → ℤ_[p])),
      (∀ n : N, e n = (n, 1)) ∧ ∀ i, e (g i) = (1, .ofAdd (Pi.single i 1)) := by
  choose π h1 h0 using hg
  let q : G →ₜ* Multiplicative (ι → ℤ_[p]) :=
    ⟨MonoidHom.mk' (fun x => .ofAdd fun i => (π i x).toAdd) fun x y => by simp only [map_mul]; rfl, IsFiniteZpModule.continuous _⟩
  have hq : ∀ i, q (g i) = .ofAdd (Pi.single i 1) := fun i => congrArg Multiplicative.ofAdd (funext fun j => by
    by_cases h : i = j
    · subst h; simp [h1]
    · simp [h0 j i h, h])
  obtain ⟨s, hs⟩ := IsFiniteZpModule.exists_lift (p := p) g
  obtain ⟨e, he⟩ := IsFiniteZpModule.exists_split q s
    (DFunLike.congr_fun (IsFiniteZpModule.pi_ext (f := q.comp s) (f' := .id _) fun i => by simp [hs, hq])) q.toMonoidHom.ker
    fun _ => Iff.rfl
  exact ⟨_, .subgroup q.toMonoidHom.ker (isClosed_singleton.preimage (map_continuous q)), e,
    fun n => e.eq_symm_apply.1 (by rw [he]; simp), fun i => e.eq_symm_apply.1 (by rw [he]; simp [hs])⟩

theorem IsFreeFamily.of_hom [Fact p.Prime] [DecidableEq ι] (q : G →ₜ* Multiplicative (ι → ℤ_[p])) {g : ι → G}
    (h : ∀ i, q (g i) = .ofAdd (Pi.single i 1)) : IsFreeFamily p g := fun i =>
  ⟨(IsFiniteZpModule.coord i).comp q, by simp [h], fun j hj => by simp [h, hj]⟩

end ArtinSoluble
