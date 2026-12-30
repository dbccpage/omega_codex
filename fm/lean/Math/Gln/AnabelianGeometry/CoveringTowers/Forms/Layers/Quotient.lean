import Gln.AnabelianGeometry.CoveringTowers.Forms.Layers.Residual
import Gln.AnabelianGeometry.CoveringTowers.Forms.Layers.Weil

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Forms.Layers

open Filter Topology Function

variable {K : Type} [Field K] [NumberField K] {p g : ℕ} [Fact p.Prime] {Y : AnabelianReciprocityLaw.Extension K}

instance isProP_kernel (Φ : GaloisAction K p g) : IsProP p Φ.kernel :=
  .of_equiv p Φ.nonempty_equiv.some.symm

omit [NumberField K] in
theorem cuspGroups_eq_empty (h : Y.HasType g 0) : Y.cuspGroups = ∅ := by
  obtain ⟨a, b, c, -, h⟩ := h
  simp [h]

omit [NumberField K] in
theorem nonempty_equiv_of_ker (h : Y.HasType g 0) {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] [IsProP p H] (f : Y.Δ →ₜ* H)
    (hf : Surjective f) (hker : ∀ x, f x = 1 → x.1 ∈ proPResidual p Y.Δ) :
    Nonempty (SurfaceGroup p g ≃ₜ* H) := by
  obtain ⟨a, b, c, hP, -⟩ := h
  have hword {A : Type} [Group A] (x : Fin g ⊕ Fin g → A) (c : Fin 0 → A) :
      AnabelianReciprocityLaw.surfaceWord (x ∘ .inl) (x ∘ .inr) c = surfaceRelator x := by
    simp [AnabelianReciprocityLaw.surfaceWord, surfaceRelator]
  have hrel : surfaceRelator (fun i => f (Sum.elim a b i)) = 1 := by
    rw [← map_surfaceRelator, ← hword _ c, Sum.elim_comp_inl, Sum.elim_comp_inr, hP.1, map_one]
  have hgen : TopologicallyGenerates (Set.range (Sum.elim a b)) :=
    topologicallyGenerates_iff.2 (AnabelianReciprocityLaw.Layers.Cusps.topologicalClosure_eq_top hP
      (fun i => Subgroup.subset_closure ⟨.inl i, rfl⟩)
      (fun i => Subgroup.subset_closure ⟨.inr i, rfl⟩) fun i => i.elim0)
  let φ := SurfaceGroup.lift p _ hrel
  have hi : Injective φ := by
    refine (injective_iff_map_eq_one φ).2 fun q hq => by_contra fun hne => ?_
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isOpen_compl_singleton (x := q)) (Ne.symm hne)
    let π := QuotientGroup.mk' N.toSubgroup
    obtain ⟨ψ, ⟨hψ, ha, hb, -⟩, -⟩ := hP.2 _ _ _ Fin.elim0
      ((hword (fun i => π (SurfaceGroup.gen p g i)) _).trans
        (by rw [← map_surfaceRelator, SurfaceGroup.surfaceRelator_gen, map_one]))
    obtain ⟨x, hx⟩ : q ∈ (f.toMonoidHom.prod ψ).range.comap (φ.toMonoidHom.prod π) := by
      refine (SurfaceGroup.topologicallyGenerates p g).mem
        ((isCompact_range (f.continuous.prodMk hψ.continuous)).isClosed.preimage
          (φ.continuous.prodMk QuotientGroup.continuous_mk)) ?_ q
      rintro _ ⟨i, rfl⟩
      refine ⟨Sum.elim a b i, Prod.ext (SurfaceGroup.lift_gen p _ hrel i).symm ?_⟩
      rcases i with i | i
      exacts [congrFun ha i, congrFun hb i]
    obtain ⟨y, hy, e⟩ : x.1 ∈ ψ.ker.map Y.Δ.subtype := by
      refine proPResidual_le ((hψ.isClosed_fiber 1).isCompact.image continuous_subtype_val).isClosed
        (fun z hz => ?_) (hker x ((congrArg Prod.fst hx).trans hq))
      obtain ⟨n, hn⟩ := IsProP.isPGroup_quotient (p := p) N.toSubgroup N.isOpen (ψ ⟨z, hz⟩)
      exact ⟨n, ⟨z, hz⟩ ^ p ^ n, (ψ.map_pow _ _).trans hn, rfl⟩
    obtain rfl : y = x := Subtype.ext e
    exact hN ((QuotientGroup.eq_one_iff q).1 ((congrArg Prod.snd hx).symm.trans hy)) rfl
  let e := Equiv.ofBijective φ ⟨hi, SurfaceGroup.lift_surjective p hrel (hgen.range_comp f hf)⟩
  exact ⟨.mk' (Continuous.homeoOfEquivCompactToT2 (f := e) φ.continuous) φ.map_mul⟩

theorem exists_kernel_surjection {E E' Γ : Type} [Group E] [TopologicalSpace E] [Group E']
    [TopologicalSpace E'] [Group Γ] {π : E →* Γ} {π' : E' →* Γ} (f : E →ₜ* E') (hf : Surjective f)
    (h : ∀ y, π' (f y) = π y) : ∃ d : π.ker →ₜ* π'.ker, Surjective d ∧ ∀ x, (d x).1 = f x := by
  refine ⟨⟨.mk' (fun x => ⟨f x, (h x).trans x.2⟩) fun _ _ => Subtype.ext (f.map_mul _ _),
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩, fun ⟨y, hy⟩ => ?_, fun _ => rfl⟩
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨⟨x, (h x).symm.trans hy⟩, rfl⟩

variable (p) in
theorem exists_quotient (h : Y.HasType g 0) : ∃ (Φ : GaloisAction K p g) (f : Y.E →ₜ* Φ.group),
    Surjective f ∧ (∀ y, Φ.proj (f y) = Y.proj y) ∧ f.toMonoidHom.ker = proPResidual p Y.Δ := by
  let M := proPResidual p Y.Δ
  have hM : IsClosed (M : Set Y.E) := isClosed_proPResidual
  have := Profinite.totallyDisconnectedSpace_quotient M hM
  let f : Y.E →ₜ* Y.E ⧸ M := ⟨QuotientGroup.mk' M, QuotientGroup.continuous_mk⟩
  have hf : Surjective f := QuotientGroup.mk_surjective
  let π : Y.E ⧸ M →ₜ* AnabelianReciprocityLaw.GaloisGroup K :=
    ⟨QuotientGroup.lift M Y.proj (proPResidual_le Y.isClosed_Δ fun x hx => ⟨0, pow_mem hx _⟩),
      (QuotientGroup.isQuotientMap_mk M).continuous_iff.2 Y.continuous⟩
  obtain ⟨d, hd, hdf⟩ := exists_kernel_surjection (π := Y.proj) (π' := π.toMonoidHom) f hf fun _ => rfl
  have : CompactSpace π.toMonoidHom.ker := hd.compactSpace d.continuous
  have : IsProP p π.toMonoidHom.ker := ⟨hd.forall.2 fun x => tendsto_subtype_rng.2 <| by
    simpa only [SubmonoidClass.coe_pow, hdf, OneMemClass.coe_one] using
      (proPResidual_le_ker_iff f).1 (QuotientGroup.ker_mk' M).ge x x.2⟩
  obtain ⟨e⟩ := nonempty_equiv_of_ker (p := p) h d hd fun x hx =>
    (QuotientGroup.eq_one_iff _).1 ((hdf x).symm.trans (congrArg Subtype.val hx))
  exact ⟨⟨.of (Y.E ⧸ M), π, .of_comp (g := f) Y.surjective, ⟨e.symm⟩⟩, f, hf, fun _ => rfl,
    QuotientGroup.ker_mk' M⟩

theorem ker_le_proPResidual (h : Y.HasType g 0) {Φ : GaloisAction K p g} (f : Y.E →ₜ* Φ.group)
    (hf : Surjective f) (hπ : ∀ y, Φ.proj (f y) = Y.proj y) :
    f.toMonoidHom.ker ≤ proPResidual p Y.Δ := by
  obtain ⟨Φ₀, f₀, hf₀, hπ₀, hker⟩ := exists_quotient p h
  have hle : f₀.toMonoidHom.ker ≤ f.toMonoidHom.ker := hker ▸ (proPResidual_le_ker_iff f).2 fun x hx =>
    tendsto_subtype_rng.1 (IsProP.tendsto_pow (p := p) (⟨f x, (hπ x).trans hx⟩ : Φ.kernel))
  obtain ⟨u, hu⟩ : ∃ u : Φ₀.group →ₜ* Φ.group, ∀ y, u (f₀ y) = f y := by
    let u := f₀.toMonoidHom.liftOfSurjective hf₀ ⟨_, hle⟩
    have hu (y) : u (f₀ y) = f y := f₀.toMonoidHom.liftOfRightInverse_comp_apply _ _ _ y
    exact ⟨⟨u, (IsQuotientMap.of_surjective_continuous hf₀ f₀.continuous).continuous_iff.2
      (f.continuous.congr fun y => (hu y).symm)⟩, hu⟩
  obtain ⟨d, hd, hdu⟩ := exists_kernel_surjection (π := Φ₀.proj.toMonoidHom) (π' := Φ.proj.toMonoidHom) u
    (hf.forall.2 fun y => ⟨_, hu y⟩) (hf₀.forall.2 fun y => (hu y ▸ hπ y).trans (hπ₀ y).symm)
  obtain ⟨e₀⟩ := Φ₀.nonempty_equiv
  obtain ⟨e⟩ := Φ.nonempty_equiv
  have : IsTopologicallyFG Φ₀.kernel := isTopologicallyFG_geometric
  have : CompactSpace Φ₀.kernel := Φ₀.toLaw.compactSpace_Δ
  have hi := IsTopologicallyFG.injective_of_surjective_of_surjective d hd
    (e.trans e₀.symm : Φ.kernel →ₜ* Φ₀.kernel) (e.trans e₀.symm).surjective
  intro y (hy : f y = 1)
  have hy₀ : Φ₀.proj (f₀ y) = 1 := by rw [hπ₀, ← hπ, hy, map_one]
  rw [← hker]
  exact congrArg Subtype.val ((injective_iff_map_eq_one d).1 hi ⟨f₀ y, hy₀⟩
    (Subtype.ext ((hdu _).trans ((hu y).trans hy))))

theorem layer_of_quotient (h : Y.HasType g 0) {Φ : GaloisAction K p g} (hΦ : Φ.IsQuotient Y)
    (P : ∀ (L : Type) [Field L] [NumberField L] (n : ℕ), (AnabelianReciprocityLaw.GaloisGroup L →ₜ* GL (Fin n) ℚ_[p]) → Prop)
    (hP : ∀ (Z : Y.Level) (V : Z.Layer p), P Z.L V.N V.ρ) (Z : Φ.toLaw.Level) (V : Z.Layer p) :
    P Z.L V.N V.ρ := by
  obtain ⟨f, hf, hπ⟩ := hΦ
  let R := Z.R.comap f.toMonoidHom f.continuous
  let r : R →ₜ* Z.R := ⟨.mk' (fun x => ⟨f x, x.2⟩) fun _ _ => Subtype.ext (f.map_mul _ _),
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hr : Surjective r := fun ⟨z, hz⟩ => by
    obtain ⟨y, rfl⟩ := hf z
    exact ⟨⟨y, hz⟩, rfl⟩
  let Z' : Y.Level := ⟨R, Z.L, Z.τ, Z.proj.comp r.toMonoidHom, Z.surjective.comp hr,
    fun y x => (Z.proj_apply (r y) x).trans (DFunLike.congr_fun (hπ y) _)⟩
  obtain ⟨d, hd, hdr⟩ := exists_kernel_surjection (π := Z'.proj) (π' := Z.proj) r hr fun _ => rfl
  have : CompactSpace Z'.proj.ker := Z'.toExtension.compactSpace_Δ
  let T : Z.H1 p →ₗ[ℚ_[p]] Z'.H1 p := (LinearMap.funLeft _ _ d).restrict fun u hu =>
    ⟨hu.1.comp d.continuous, fun x y => by simp only [LinearMap.funLeft_apply, map_mul, hu.2.1],
      fun x hx => (notMem_cuspidal (cuspGroups_eq_empty h) _ hx).elim⟩
  have hT : Bijective T := by
    refine ⟨fun u v e => Subtype.ext (hd.injective_comp_right (congrArg Subtype.val e)), fun u => ?_⟩
    have h₀ (x) (hx : d x = 1) : u.1 x = 0 := by
      refine eq_zero_of_mem_proPResidual (P := Y.Δ)
        ⟨.mk' (fun x : Z'.proj.ker => x.1.1) fun _ _ => rfl,
          continuous_subtype_val.comp continuous_subtype_val⟩
        (Subtype.val_injective.comp Subtype.val_injective) (fun y hy => ?_) u.2.1 u.2.2.1
        (ker_le_proPResidual h f hf hπ
          (congrArg Subtype.val ((hdr x).symm.trans (congrArg Subtype.val hx))))
      obtain ⟨n, hn⟩ := IsProP.exists_pow_mem (p := p) (U := Z.R.toSubgroup.subgroupOf Φ.kernel)
        (Z.R.isOpen.preimage continuous_subtype_val) ⟨f y, (hπ y).trans hy⟩
      have hn' : f (y ^ p ^ n) ∈ Z.R := by rwa [map_pow]
      exact ⟨n, ⟨⟨_, hn'⟩, (Z'.mem_ker_proj _).2 (pow_mem hy _)⟩, rfl⟩
    have hu (x) : u.1 (surjInv hd (d x)) = u.1 x := by
      have := u.2.2.1 x (x⁻¹ * surjInv hd (d x))
      rwa [mul_inv_cancel_left, h₀ (x⁻¹ * _) (by simp [surjInv_eq hd]), add_zero] at this
    refine ⟨⟨fun z => u.1 (surjInv hd z), ?_, hd.forall₂.2 fun x y => ?_,
      fun x hx => (notMem_cuspidal rfl _ hx).elim⟩, Subtype.ext (funext hu)⟩
    · exact (IsQuotientMap.of_surjective_continuous hd d.continuous).continuous_iff.2
        (u.2.1.congr fun x => (hu x).symm)
    · simp only [← map_mul, hu, u.2.2.1]
  refine hP Z' ⟨V.N, V.basis.map (.ofBijective T hT), V.ρ, fun y x => ?_⟩
  have : d (MulAut.conjNormal y x) = MulAut.conjNormal (r y) (d x) := Subtype.ext <| by
    rw [hdr, MulAut.conjNormal_apply, MulAut.conjNormal_apply, hdr, map_mul, map_mul, map_inv]
  have key := V.conj (r y) (d x)
  rw [← this] at key
  exact key

end MainClauses.AnabelianReciprocity.Tower.Forms.Layers
