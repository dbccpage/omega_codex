import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CurveTowers.Main

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.AbsoluteGenusZero IntermediateField ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll)
open AbsoluteGrothendieck.L0 (Qb)
theorem kernel_auxiliary_relation {Γ O : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [Group O] [TopologicalSpace O] [Pf O] [T2Space O] {f : Γ →* O} (fc : Continuous f) {J : Set Γ} {S : Set O}
    (h1 : ∀ t ∈ J, f t ∈ S) (h2 : ∀ u ∈ S, ∃ t ∈ J, f t = u) (h3 : ∀ U : Subgroup Γ, U.Normal → IsOpen (U : Set Γ) → J ⊆ U → f.ker ≤ U) (N : Subgroup O) [N.Normal] (hN : N = (Subgroup.closure S).topologicalClosure) (s : Γ) :
    f s ∈ N ↔ ∀ U : Subgroup Γ, U.Normal → IsOpen (U : Set Γ) → J ⊆ U → s ∈ U := by
  have cN : IsClosed (N : Set O) := hN ▸ Subgroup.isClosed_topologicalClosure _
  refine ⟨fun m U nU oU jU => ?_, fun H => ?_⟩
  · have cl : IsClosed ((U.map f : Subgroup O) : Set O) := ((U.isClosed_of_isOpen oU).isCompact.image fc).isClosed
    have le : N ≤ U.map f := hN ▸ Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun u hu => let ⟨t, a, b⟩ := h2 u hu; ⟨t, jU a, b⟩) cl
    obtain ⟨u, hu, e⟩ := le m
    have : s * u⁻¹ ∈ U := h3 U nU oU jU (by rw [MonoidHom.mem_ker, map_mul, map_inv, e, mul_inv_cancel])
    simpa using U.mul_mem this hu
  · by_contra o
    have := SO.CurveTowers₂.totallyDisconnectedSpace_quotient_closed N
    obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := O ⧸ N) (U := {(QuotientGroup.mk (f s) : O ⧸ N)}ᶜ) isOpen_compl_singleton (fun e => o ((QuotientGroup.eq_one_iff _).1 (Eq.symm e)))
    have := H (W.toSubgroup.comap ((QuotientGroup.mk' N).comp f)) (W.isNormal'.comap _) (W.isOpen'.preimage (QuotientGroup.continuous_mk.comp fc)) fun t ht =>
      show (QuotientGroup.mk (f t) : O ⧸ N) ∈ W.toSubgroup from ((QuotientGroup.eq_one_iff _).2 (hN ▸ Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (h1 t ht)))) ▸ one_mem _
    exact hW this rfl
theorem exists_place_inertia_conj₂ {k F : Type} [Field k] [Field F] [Algebra k F] {Y : IntermediateField k F} {s : Ge Y} (b : Ge Y) (h : ∃ V, IsPlaceTrivialOnConstants k V ∧ ∀ x ∈ V, V.valuation (s.1 x - x) < 1) : ∃ V, IsPlaceTrivialOnConstants k V ∧ ∀ x ∈ V, V.valuation ((b * s * b⁻¹).1 x - x) < 1 := by
  obtain ⟨V, hV, hs⟩ := h
  let σ : F ≃ₐ[Y] F := b.1⁻¹
  have e1 : ∀ y, σ (b.1 y) = y := fun y => by simp [σ, AlgEquiv.aut_inv]
  refine ⟨V.comap (σ : F →+* F), pl_comap_algEquiv Y hV σ, fun x hx => ?_⟩
  rw [valuation_comap_algEquiv_lt_one_iff, show σ ((b * s * b⁻¹).1 x - x) = s.1 (σ x) - σ x by rw [map_sub]; exact congrArg (· - σ x) (e1 (s.1 (σ x)))]
  exact hs _ hx
theorem filledLayersClosedSurfaces_holds : FilledLayersClosedSurfaces := by
  rintro l _ K κ P E _ _ _ _ _ _ _ _ _ _ _ 𝓘 j π - - - ⟨k, κ', _, _, _, ac, ⟨ι⟩, F, _, _, _, M, C, θ, h, mc, -⟩ O
  have : CharZero κ' := ι.charZero
  have : CharZero k := (algebraMap k κ').charZero
  have : IsAlgClosed κ' := IsAlgClosure.isAlgClosed k
  have : Algebra.IsAlgebraic k κ' := IsAlgClosure.isAlgebraic
  let _ : Algebra κ' F := θ.toRingHom.toAlgebra
  have : IsScalarTower k κ' F := IsScalarTower.of_algebraMap_eq fun a => (θ.commutes a).symm
  obtain ⟨t, ht⟩ := mc.1.1
  obtain ⟨C', r, mc', hr⟩ := AbsoluteGenusZero.change_of_constants_adjoin (k' := κ') mc ht
  have := mc'.1.2.2.2.1
  let ιO : O.toSubgroup →* P := O.toSubgroup.subtype
  have ie : Topology.IsOpenEmbedding ιO := O.isOpen.isOpenEmbedding_subtypeVal
  have oj : IsOpen ((ιO.range.comap (h.comp r) : Subgroup _) : Set (Ge (adjoin κ' (t : Set F)))) := ie.isOpen_range.preimage mc'.2.1
  obtain ⟨Y, le, hy, -⟩ := exists_fixedField_of_isOpen₂ (ιO.range.comap (h.comp r)) oj
  obtain ⟨cv, f, fs, hf, -⟩ := exists_curve_layer_classes_forall_prime (p := l) mc' ie le hy
  have := cv.2.2.2.1
  have := compactSpace_geometricGroup₂ (M := Y)
  obtain ⟨g, gc, ge, gr⟩ := exists_continuous_inclusion_geometricGroup le
  have gi : Function.Injective g := fun s t e => Subtype.ext (AlgEquiv.ext fun x => by rw [← ge, e, ge])
  have rg : g.range = ιO.range.comap (h.comp r) := le_antisymm (by rintro _ ⟨s, rfl⟩; exact (hy _).2 fun z m => (ge s z).trans (s.1.commutes ⟨z, m⟩)) fun s m => gr s ((hy s).1 m)
  have go : Topology.IsOpenEmbedding g := ⟨(gc.isClosedEmbedding gi).isEmbedding, by convert oj using 1; exact congrArg SetLike.coe rg⟩
  have fe : ∀ s, ιO (f s) = (h.comp r) (g s) := fun s => hf s (g s) fun z => (ge s z).symm
  have fc : Continuous f := ie.isInducing.continuous_iff.2 (by convert mc'.2.1.comp gc using 1; exact funext fe)
  have lift : ∀ x s, (h.comp r) s = ιO x → ∃ t, g t = s ∧ f t = x := fun x s e => by
    obtain ⟨t, rfl⟩ := rg.ge (show (h.comp r) s ∈ ιO.range from ⟨x, e.symm⟩)
    exact ⟨t, rfl, ie.injective ((fe t).trans e)⟩
  have hI := mc'.2.2.2.2.2
  let J : Set (Ge Y) := {s | ∃ V, IsPlaceTrivialOnConstants κ' V ∧ ∀ x ∈ V, V.valuation (s.1 x - x) < 1}
  let S : Set O.toSubgroup := {u | u.1 ∈ ⋃₀ 𝓘}
  have h1 : ∀ t ∈ J, f t ∈ S := fun t ⟨V, v, w⟩ => ⟨_, hI.ge ⟨V, v, rfl⟩, g t, fun x m => by rw [ge]; exact w x m, (fe t).symm⟩
  have h2 : ∀ u ∈ S, ∃ t ∈ J, f t = u := by
    rintro u ⟨_, m, q⟩
    obtain ⟨V, v, rfl⟩ := hI.le m
    obtain ⟨s, w, e⟩ := q
    obtain ⟨t, rfl, rfl⟩ := lift u s e
    exact ⟨t, ⟨V, v, fun x m => ge t x ▸ w x m⟩, rfl⟩
  have h3 : ∀ U : Subgroup (Ge Y), U.Normal → IsOpen (U : Set (Ge Y)) → J ⊆ U → f.ker ≤ U := fun U _ oU jU t e => by
    have := ker_le_of_inertia_mem (h.comp r) mc'.2.2.2.1 (U.map g) (go.isOpenMap _ oU) (fun V v o s w => by
      obtain ⟨t, rfl, -⟩ := lift 1 s ((o.le ⟨s, w, rfl⟩).trans (map_one ιO).symm)
      exact ⟨t, jU ⟨V, v, fun x m => ge t x ▸ w x m⟩, rfl⟩) (show (h.comp r) (g t) = 1 by rw [← fe, MonoidHom.mem_ker.1 e, map_one])
    exact (Subgroup.mem_map_iff_mem gi).1 this
  have cj : ∀ u ∈ S, ∀ c, c * u * c⁻¹ ∈ S := fun u hu c => by
    obtain ⟨t, ht, rfl⟩ := h2 u hu
    obtain ⟨b, rfl⟩ := fs c
    rw [← map_inv, ← map_mul, ← map_mul]
    exact h1 _ (exists_place_inertia_conj₂ b ht)
  have nS : (Subgroup.closure S).Normal := by
    have e : Subgroup.normalClosure S = Subgroup.closure S := congrArg Subgroup.closure (Set.Subset.antisymm (fun x hx => by
      obtain ⟨a, ha, ic⟩ := Group.mem_conjugatesOfSet_iff.1 hx
      obtain ⟨d, rfl⟩ := isConj_iff.1 ic
      exact cj a ha d) Group.subset_conjugatesOfSet)
    exact e ▸ Subgroup.normalClosure_normal
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  have : Pf O.toSubgroup := {}
  have := ie.isEmbedding.t2Space
  let N : Subgroup O.toSubgroup := (Subgroup.closure S).topologicalClosure
  have nN : N.Normal := Subgroup.is_normal_topologicalClosure _
  have cN : IsClosed (N : Set O.toSubgroup) := Subgroup.isClosed_topologicalClosure _
  have pf : Pf (O.toSubgroup ⧸ N) := { toTotallyDisconnectedSpace := SO.CurveTowers₂.totallyDisconnectedSpace_quotient_closed N }
  let m : Ge Y →* O.toSubgroup ⧸ N := (QuotientGroup.mk' N).comp f
  have mc0 : Continuous m := QuotientGroup.continuous_mk.comp fc
  have ms : Function.Surjective m := (QuotientGroup.mk'_surjective N).comp fs
  have mk : ∀ s, m s = 1 ↔ s ∈ NuS Y ∅ Set.univ := fun s => ((QuotientGroup.eq_one_iff _).trans (kernel_auxiliary_relation fc h1 h2 h3 N rfl s)).trans
    ⟨fun H => Subgroup.mem_sInf.2 fun U ⟨a, b, _, d⟩ => H U a b fun t ⟨V, v, w⟩ => d V v (Set.notMem_empty _) t w, fun H U a b d => Subgroup.mem_sInf.1 H U ⟨a, b, fun _ _ _ => trivial, fun V v _ t w => d ⟨V, v, w⟩⟩⟩
  have : CharZero (algebraicClosure κ' F) := charZero_of_injective_algebraMap (algebraMap κ' _).injective
  have : IsAlgClosed (algebraicClosure κ' F) := IsAlgClosure.isAlgClosed κ'
  have hι : Nonempty (algebraicClosure κ' F →+* Qb l) := ⟨ι.comp (RingEquiv.ofBijective (algebraMap κ' (algebraicClosure κ' F)) IsAlgClosed.algebraMap_bijective_of_isIntegral).symm.toRingHom⟩
  obtain ⟨⟨n, hn⟩, -⟩ := geometricGroup_comparison l κ' F Y ∅ cv
  obtain ⟨G, _, _, _, _, a, b, h', pre, c', s', k'⟩ := ProSigmaSurfaceGroups.exists_proP_surface_quotient_ker_NuS Set.univ cv hι hn
  obtain ⟨φ, cφ, eφ⟩ := CurveSurfaceGroup.as_lift h' m c' s' mc0 fun γ e => (mk γ).2 (k'.le e)
  obtain ⟨ψ, cψ, eψ⟩ := CurveSurfaceGroup.as_lift m h' mc0 ms c' fun γ e => (k'.ge ((mk γ).1 e) : γ ∈ h'.ker)
  have ψφ : ∀ u, ψ (φ u) = u := fun u => by obtain ⟨γ, rfl⟩ := s' u; rw [eφ, eψ]
  have φψ : ∀ u, φ (ψ u) = u := fun u => by obtain ⟨γ, rfl⟩ := ms u; rw [eψ, eφ]
  refine ⟨O.toSubgroup ⧸ N, inferInstance, inferInstance, pf, QuotientGroup.mk' N, n, fun i => φ (a i), fun i => φ (b i), ⟨QuotientGroup.continuous_mk, QuotientGroup.mk'_surjective N, by rw [QuotientGroup.ker_mk']; rfl⟩, ?_, fun T _ _ u v ξ q => ?_⟩
  · rw [ClosedSurfaceTowers.Cv.rel_nil_eq_prod_commutators]
    exact (ProSigmaSurfaceGroups.rel_comp_map φ a b).trans ((congrArg φ pre.1).trans (map_one φ))
  · obtain ⟨t, ⟨t0, ta, tb⟩, tu⟩ := pre.2 T (fun _ _ _ => trivial) u v ((ClosedSurfaceTowers.Cv.rel_nil_eq_prod_commutators u v ξ).symm.trans q)
    refine ⟨t.comp ψ, ⟨t0.comp_continuous cψ, fun i => (congrArg t (ψφ _)).trans (congrFun ta i), fun i => (congrArg t (ψφ _)).trans (congrFun tb i), fun c => c.elim0⟩, fun s ⟨s0, sa, sb, _⟩ => ?_⟩
    have := tu (s.comp φ) ⟨s0.comp_continuous cφ, funext sa, funext sb⟩
    exact MonoidHom.ext fun u => by rw [← this]; exact (congrArg s (φψ u)).symm
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
