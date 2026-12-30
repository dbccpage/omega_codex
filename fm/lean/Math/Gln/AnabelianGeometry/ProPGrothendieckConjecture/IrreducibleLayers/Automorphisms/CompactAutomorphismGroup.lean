import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Automorphisms.InnerModuloSubgroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.ProPSurfaceGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.MaximalProcyclicSubgroups

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceGroupOuterActions.A ProPGrothendieck.SurfaceActionWeightCriterion
theorem exists_normalizer_open_part_kernel_inner {A Γ E : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [T2Space A] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]
    [TotallyDisconnectedSpace Γ] [Group E] [TopologicalSpace E] [CompactSpace E] (κ : E →* A) (π : E →* Γ) (cκ : Continuous κ) (cπ : Continuous π) (J I : Subgroup A) [I.Normal] (o : IsOpen (I : Set A))
    (hk : ∀ e, π e = 1 → κ e ∈ J) (hI : ∀ c ∈ I, (∀ k ∈ κ.range, c * k * c⁻¹ * k⁻¹ ∈ J) → c ∈ J) (S : Subgroup (A × Γ)) (cS : IsClosed (S : Set (A × Γ))) (hS : ∀ c ∈ J, (c, 1) ∈ S)
    (ar : ∀ᶠ s in 𝓝 (1 : Γ), ∃ c, (c, s) ∈ S ∧ ∀ e, ∃ e', κ e' = c * κ e * c⁻¹ ∧ π e' = s * π e * s⁻¹) :
    ∃ (H : Subgroup (A × Γ)) (V : OpenNormalSubgroup Γ), IsClosed (H : Set (A × Γ)) ∧ (∀ e, (κ e, π e) ∈ H) ∧ (∀ s ∈ V, ∃ c ∈ I, (c, s) ∈ H) ∧ (∀ c ∈ I, (c, 1) ∈ H → c ∈ J) ∧ ∀ x ∈ H, x.1 ∈ I → x.2 ∈ V → x ∈ S := by
  let H := conjIntoSelfSubgroup (κ.prod π).range (isCompact_range (cκ.prodMk cπ)).isClosed
  have hH : ∀ x, x ∈ H.toSubgroup ↔ ∀ e, ∃ e', κ e' = x.1 * κ e * x.1⁻¹ ∧ π e' = x.2 * π e * x.2⁻¹ := fun x =>
    ⟨fun h e => (h _ ⟨e, rfl⟩).imp fun _ r => Prod.ext_iff.1 r, by rintro h _ ⟨e, rfl⟩; exact (h e).imp fun _ r => Prod.ext r.1 r.2⟩
  have cH : IsClosed (H.toSubgroup : Set (A × Γ)) := H.isClosed'
  generalize H.toSubgroup = H at hH cH
  have ke : ∀ c ∈ I, (c, 1) ∈ H → c ∈ J := fun c m h => hI c m (by
    rintro _ ⟨e, rfl⟩
    obtain ⟨e', u, v⟩ := (hH _).1 h e
    rw [← u, ← map_inv, ← map_mul]
    exact hk _ (by simp [v]))
  have : CompactSpace ↥(S ⊓ H) := isCompact_iff_compactSpace.1 (cS.inter cH).isCompact
  let ρ : ↥(S ⊓ H) →* Γ := (MonoidHom.snd _ _).comp (Subgroup.subtype _)
  have pc : Continuous ρ := continuous_snd.comp continuous_subtype_val
  have po : IsOpen (ρ.range : Set Γ) := ρ.range.isOpen_of_mem_nhds (g := 1) (ar.mono fun s ⟨c, u, v⟩ => ⟨⟨(c, s), u, (hH _).2 v⟩, rfl⟩)
  have : CompactSpace ρ.range := isCompact_iff_compactSpace.1 (isCompact_range pc)
  have om : IsOpenMap ρ := po.isOpenMap_subtype_val.comp (ρ.rangeRestrict.isOpenMap_of_sigmaCompact ρ.rangeRestrict_surjective (pc.subtype_mk _))
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (om _ (o.preimage (continuous_fst.comp continuous_subtype_val))) ⟨1, I.one_mem, rfl⟩
  refine ⟨H, V, cH, fun e => (hH _).2 fun d => ⟨e * d * e⁻¹, by simp, by simp⟩, fun s m => ?_, ke, fun x m u v => ?_⟩
  · obtain ⟨t, a, rfl⟩ := hV m
    exact ⟨_, a, t.2.2⟩
  · obtain ⟨t, a, b⟩ := hV v
    have e : x * t.1⁻¹ = (x.1 * t.1.1⁻¹, 1) := Prod.ext rfl (mul_inv_eq_one.2 b.symm)
    have : (x.1 * t.1.1⁻¹, 1) ∈ S := hS _ (ke _ (mul_mem u (inv_mem a)) (e ▸ mul_mem m (inv_mem t.2.2)))
    rw [← e] at this
    simpa using mul_mem this t.2.1
theorem f1_aut {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) : ∃ (A : Type) (_ : Group A) (_ : TopologicalSpace A) (_ : IsTopologicalGroup A) (_ : CompactSpace A) (_ : T2Space A) (K : A →* MulAut Y.Q) (J : Y.Q →* A)
    (S : Subgroup (A × ℤ_[p]ˣ)), Function.Injective K ∧ (∀ c : MulAut Y.Q, Continuous c ↔ ∃ u, K u = c) ∧ (∀ q, K (J q) = MulAut.conj q) ∧ IsClosed (S : Set (A × ℤ_[p]ˣ)) ∧
    (∀ u v, (u, v) ∈ S ↔ ∀ l m : Y.Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (K u ∘ Y.a) (K u ∘ Y.b) l m = v * om p Y.a Y.b l m) ∧
    (∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (k : E →* A), (∀ x, Continuous fun e => K (k e) x) → Continuous k) ∧
    ∀ (G : Subgroup A) (N : OpenSubgroup Y.Q), (∀ c, CentralizesModuloInner (G.map K) c → (∀ q, (c q)⁻¹ * q ∈ N) → c ∈ MulAut.conj.range) → ∃ I : Subgroup A, I.Normal ∧
      IsOpen (I : Set A) ∧ J.range ≤ I ∧ ∀ c ∈ I, (∀ k ∈ G, c * k * c⁻¹ * k⁻¹ ∈ J.range) → c ∈ J.range := by
  have he := endomorphismsEquicontinuous_of_proP (fun U o _ => Y.pro ⟨U, o⟩) Y.sf
  have := continuousMul_meM_of_equicontinuous he
  have := compactSpace_meM_of_equicontinuous he
  refine ⟨(meM Y.Q)ˣ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, meK, innerAutomorphismUnit, f1S p Y.a Y.b, injective_units_to_mulAut,
    fun c => ⟨fun h => ⟨unitOfContinuousMulAut c h (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := c.toEquiv) h), rfl⟩, ?_⟩, fun _ => rfl, f1S_closed p Y.a Y.b, fun _ _ => Iff.rfl, fun E _ _ _ k h => ?_, exists_open_normal_centralizer_mod_inner Y⟩
  · rintro ⟨u, rfl⟩
    exact continuous_endomorphism_apply u.1
  · have c0 : Continuous fun e => (k e).1 := continuous_of_continuous_meF_apply h
    exact Units.continuous_iff.2 ⟨c0, (c0.comp continuous_inv).congr fun e => congrArg Units.val (map_inv k e)⟩
theorem f1_grp (z1 : Z1) (fi : IrreducibleLayersFiniteIndex) {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) {Γ E : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (j : Y.Q →* E) (κ : E →* MulAut Y.Q) (π : E →* Γ) (χ : Γ →* ℤ_[p]ˣ) (cj : Continuous j) (cκ : Continuous fun z : E × Y.Q => κ z.1 z.2)
    (cπ : Continuous π) (cχ : Continuous χ) (hk : π.ker = j.range) (kj : ∀ q, κ (j q) = MulAut.conj q) (gl : IrreducibleOnCofinalLayers p (cs κ.range))
    (ar : ∀ᶠ s in 𝓝 (1 : Γ), ∃ c : MulAut Y.Q, Continuous c ∧ (∀ l m : Y.Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (c ∘ Y.a) (c ∘ Y.b) l m = χ s * om p Y.a Y.b l m) ∧
      ∀ e, ∃ e', κ e' = c * κ e * c⁻¹ ∧ π e' = s * π e * s⁻¹) :
    ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H) (_ : T2Space H) (μ : H →* MulAut Y.Q) (ρ : H →* Γ) (δ : E →* H) (N : Subgroup H) (_ : CompactSpace N) (i : Y.Q →* N),
      (∀ e, μ (δ e) = κ e ∧ ρ (δ e) = π e) ∧ (∀ x, Continuous (μ x)) ∧ Continuous ρ ∧ N.Normal ∧ IsOpen (N.map ρ : Set Γ) ∧ Continuous i ∧ Function.Injective i ∧ (∀ n : N, ρ n = 1 ↔ n ∈ i.range) ∧
      (∀ (n : N) q, i (μ n q) = n * i q * n⁻¹) ∧ (∀ n ∈ N, ∀ l m : Y.Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (μ n ∘ Y.a) (μ n ∘ Y.b) l m = χ (ρ n) * om p Y.a Y.b l m) ∧
      (∀ e, κ e = 1 → π e ∈ N.map ρ → δ e ∈ N) ∧ IrreducibleOnCofinalLayers p (cs ((N.comap δ).map κ)) := by
  have hP : ProP p Y.Q := fun U o _ => Y.pro ⟨U, o⟩
  obtain ⟨A, _, _, _, _, _, K, J, S, ki, lift, KJ, cS, hS, into, inn⟩ := f1_aut Y
  obtain ⟨k, rfl⟩ : ∃ k : E →* A, K.comp k = κ := by
    choose k0 h0 using fun e => (lift (κ e)).1 (cκ.comp (Continuous.prodMk_right e))
    exact ⟨.mk' k0 fun u v => ki (by rw [map_mul, h0, h0, h0, map_mul]), MonoidHom.ext h0⟩
  have ck : Continuous k := into E k fun x => cκ.comp (f := fun e => (e, x)) (by fun_prop)
  have kJ : ∀ q, k (j q) = J q := fun q => ki ((kj q).trans (KJ q).symm)
  have pj : ∀ q, π (j q) = 1 := fun q => hk.ge ⟨q, rfl⟩
  obtain ⟨⟨N₀, h1⟩, h2⟩ := centralizer_discrete_and_Gl_open_subgroup Y j z1 fi _ cκ kj gl (S.comap (k.prod 1)) (cS.preimage (f := fun e => (k e, 1)) (by fun_prop)) fun e => hS (k e) 1
  obtain ⟨I, _, i1, i2, i3⟩ := inn k.range N₀ (by rwa [← MonoidHom.range_comp])
  obtain ⟨H, V, a1, a2, a3, a4, a5⟩ := exists_normalizer_open_part_kernel_inner k π ck cπ J.range I i1 (fun e m => by obtain ⟨q, rfl⟩ := hk.le m; exact ⟨q, (kJ q).symm⟩) i3
    (S.comap ((MonoidHom.id _).prodMap χ)) (cS.preimage (f := fun x : A × Γ => (x.1, χ x.2)) (by fun_prop))
    (by rintro _ ⟨q, rfl⟩; exact (hS (J q) (χ 1)).2 fun l m _ _ => by simp [om, KJ])
    (ar.mono fun s ⟨c, u, v, w⟩ => by
      obtain ⟨c, rfl⟩ := (lift c).1 u
      exact ⟨c, (hS c (χ s)).2 v, fun e => (w e).imp fun e' r => ⟨ki (by rw [map_mul, map_mul, map_inv]; exact r.1), r.2⟩⟩)
  have : CompactSpace H := isCompact_iff_compactSpace.1 a1.isCompact
  let δ : E →* H := (k.prod π).codRestrict H a2
  have cδ : Continuous δ := (ck.prodMk cπ).subtype_mk _
  let N : Subgroup H := (I.prod V.toSubgroup).comap H.subtype
  have oN : IsOpen (N : Set H) := (i1.prod V.isOpen).preimage continuous_subtype_val
  have jN : ∀ q, δ (j q) ∈ N := fun q => ⟨i2 ⟨q, (kJ q).symm⟩, show π (j q) ∈ V.toSubgroup from pj q ▸ one_mem _⟩
  let i : Y.Q →* N := (δ.comp j).codRestrict N jN
  have hi : ∀ q, (i q).1.1 = (J q, 1) := fun q => Prod.ext (kJ q) (pj q)
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, K.comp ((MonoidHom.fst _ _).comp H.subtype), (MonoidHom.snd _ _).comp H.subtype, δ, N,
    isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen oN).isCompact, i, fun _ => ⟨rfl, rfl⟩, fun _ => (lift _).2 ⟨_, rfl⟩, continuous_snd.comp continuous_subtype_val, inferInstance,
    Subgroup.isOpen_mono (fun s m => let ⟨c, u, v⟩ := a3 s m; ⟨⟨_, v⟩, ⟨u, m⟩, rfl⟩) V.isOpen, (cδ.comp cj).subtype_mk _, (injective_iff_map_eq_one _).2 fun q e => ?_, fun n => ⟨fun e => ?_, ?_⟩,
    fun n q => Subtype.ext (Subtype.ext ?_), fun n m => (hS n.1.1 (χ n.1.2)).1 (a5 _ n.2 m.1 m.2), fun e u ⟨n, v, w⟩ => ⟨?_, ?_⟩, h2 _ (oN.preimage cδ) (by rintro _ ⟨q, rfl⟩; exact jN q)⟩
  · have := hi q
    rw [e] at this
    exact NodalSurfaceGroup.as_center hP (surfaceSystem_top_of_isProPSurfaceGroup Y.sf) fun y => eq_mul_inv_iff_mul_eq.1 (by simpa [KJ] using congrArg (fun u => K u.1 y) this)
  · obtain ⟨⟨⟨c, s⟩, u⟩, v⟩ := n
    obtain rfl : s = 1 := e
    obtain ⟨q, rfl⟩ := a4 c v.1 u
    exact ⟨q, Subtype.ext (Subtype.ext (hi q))⟩
  · rintro ⟨q, rfl⟩
    exact pj q
  · show (i _).1.1 = n.1.1 * (i q).1.1 * n.1.1⁻¹
    rw [hi, hi]
    exact Prod.ext (ki (MulEquiv.ext fun x => by simp [KJ])) (by simp)
  · show k e ∈ I
    rw [ki (a₁ := k e) (a₂ := 1) (u.trans (map_one K).symm)]
    exact one_mem _
  · show π e ∈ V.toSubgroup
    exact w ▸ v.2
end ProPGrothendieck.IR
