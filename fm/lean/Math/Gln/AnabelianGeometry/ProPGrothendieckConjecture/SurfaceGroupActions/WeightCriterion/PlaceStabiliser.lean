import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Topology
private theorem exists_finite_fixing_subset_of_mem_nhds_one {p : ℕ} [Fact p.Prime] {U : Set (padicAbsGaloisGroup p)} (h : U ∈ 𝓝 1) : ∃ T : Set (Qb p), T.Finite ∧ ∀ σ : padicAbsGaloisGroup p, (∀ a ∈ T, σ a = a) → σ ∈ U := by
  rw [krullTopology_mem_nhds_one_iff] at h
  obtain ⟨E, d, h⟩ := h
  obtain ⟨T, rfl⟩ := E.fg_of_fg_toSubalgebra (Subalgebra.fg_of_fg_toSubmodule ((Submodule.fg_iff_finiteDimensional _).2 d))
  exact ⟨T, T.finite_toSet, fun σ k => h ((mem_fixingSubgroup_adjoin_iff _ _).2 k)⟩
private theorem m2_gen (k M : Type) [Field k] [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] :
    ∃ T : Set M, T.Finite ∧ ∀ (N : Type) [Field N] (f g : M →+* N), (∀ a, f (algebraMap k M a) = g (algebraMap k M a)) → (∀ z ∈ T, f z = g z) → f = g := by
  let b := Module.finBasis (RatFunc k) M
  refine ⟨insert (algebraMap (RatFunc k) M RatFunc.X) (Set.range b), (Set.finite_range b).insert _, fun N _ f g c h => ?_⟩
  have r : f.comp (algebraMap (RatFunc k) M) = g.comp (algebraMap (RatFunc k) M) := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial k)) (Polynomial.ringHom_ext (fun a => ?_) ?_)
    · have := c a
      rw [IsScalarTower.algebraMap_apply k (RatFunc k) M] at this
      simpa using this
    · simpa using h _ (Set.mem_insert _ _)
  ext z
  rw [← b.sum_repr z, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_mul, h _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)]
  exact congrArg (· * _) (DFunLike.congr_fun r _)
section
variable {E K : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Field K] (Φ : E →* RingAut K)
private def m2_st (T : Set K) : Subgroup E := (fixingSubgroup (RingAut K) T).comap Φ
omit [TopologicalSpace E] [IsTopologicalGroup E] in
private theorem m2_mem {T : Set K} {e : E} : e ∈ m2_st Φ T ↔ ∀ z ∈ T, Φ e z = z := mem_fixingSubgroup_iff _
omit [IsTopologicalGroup E] in
private theorem m2_op (o : ∀ z, IsOpen {e | Φ e z = z}) {T : Set K} (h : T.Finite) : IsOpen (m2_st Φ T : Set E) := by
  convert h.isOpen_biInter fun z _ => o z using 1
  ext e
  simp [m2_mem]
private theorem exists_finite_fixing_subset_openSubgroup [CompactSpace E] (i : Function.Injective Φ) (o : ∀ z, IsOpen {e | Φ e z = z}) (U : OpenSubgroup E) :
    ∃ T : Set K, T.Finite ∧ ∀ e, (∀ z ∈ T, Φ e z = z) → e ∈ U := by
  obtain ⟨T, h⟩ := U.isOpen.isClosed_compl.isCompact.elim_finite_subcover (fun z => (m2_st Φ {z} : Set E)ᶜ)
    (fun z => ((m2_st Φ {z}).isClosed_of_isOpen (m2_op Φ o (Set.finite_singleton z))).isOpen_compl) fun e n => by
      by_contra k
      simp only [Set.mem_iUnion, Set.mem_compl_iff, not_exists, not_not, SetLike.mem_coe, m2_mem] at k
      have : e = 1 := i (RingEquiv.ext fun z => by rw [k z z rfl, map_one]; rfl)
      exact n (this ▸ U.one_mem)
  refine ⟨T, T.finite_toSet, fun e k => by_contra fun n => ?_⟩
  obtain ⟨z, m, l⟩ := Set.mem_iUnion₂.1 (h n)
  exact l ((m2_mem Φ).2 fun w r => r ▸ k z m)
end
theorem lb_M2 : M2 := by
  intro p _ X D E J _ _ _ _ _ _ _ _ _ _ _ C ι pr y u g _ op ⟨_, _, _, _, se, inj, o, ga, ov, _⟩ L μ Θ π π' ⟨t1, t2⟩ hπ U
  have cs : ∀ e a, C.Φ e (C.cs a) = C.cs (pr e a) := fun e a => by rw [MarkedGraphOfGroups.Cv.cs, ov]; exact congrArg _ ((se e).1 a)
  have ci : Function.Injective C.cs := (algebraMap C.M (CrossedProductExtension.Fx C.π)).injective.comp (algebraMap (Qb p) C.M).injective
  have tc : ∀ a, Θ (C.cs a) = X.c a := fun a => (t1 _).trans (by rw [μ.commutes]; rfl)
  have pc : Continuous pr := continuous_of_continuousAt_one _ fun V h => by
    rw [map_one] at h
    obtain ⟨T, f, h⟩ := exists_finite_fixing_subset_of_mem_nhds_one h
    exact Filter.mem_map.2 <| Filter.mem_of_superset ((m2_op C.Φ o (f.image C.cs)).mem_nhds (one_mem _)) fun e k =>
      h _ fun a m => ci ((cs e a).symm.trans ((m2_mem _).1 k _ ⟨a, m, rfl⟩))
  have key : ∀ γ ∈ X.PointwiseFixingSubgroup L, ∀ z : CrossedProductExtension.Fx C.π, Θ (C.Φ (ι (π' γ)) z) = γ (Θ z) := fun γ m z => by
    let γ' : X.Ω ≃ₐ[L] X.Ω := { γ.toRingEquiv with commutes' := fun w => mem_Fx_iff_forall_apply_eq.1 m _ w.2 }
    let γ0 : ClassGroupPTorsion.GaM C.M := { Θ.trans (γ.toRingEquiv.trans Θ.symm) with
      commutes' := fun w => Θ.symm_apply_eq.2 (by rw [t1]; exact (congrArg γ (t1 w)).trans (mem_Fx_iff_forall_apply_eq.1 m _ (μ w).2)) }
    rw [hπ γ' γ fun _ => rfl, t2 γ0 γ' fun w => (Θ.apply_symm_apply _).symm, ga]
    exact Θ.apply_symm_apply _
  obtain ⟨T0, f0, h0⟩ := m2_gen (Qb p) C.M
  obtain ⟨T1, f1, h1⟩ := exists_finite_fixing_subset_openSubgroup C.Φ inj o U
  let U0 := m2_st C.Φ (algebraMap C.M _ '' T0)
  have o0 : IsOpen (U0.map pr : Set (padicAbsGaloisGroup p)) := by
    convert op.isOpenMap_subtype_val _ (isOpen_map_subgroup_of_surjective pr.rangeRestrict (pc.subtype_mk _) pr.rangeRestrict_surjective U0 (m2_op _ o (f0.image _))) using 1
    rw [Subgroup.coe_map, Subgroup.coe_map, Set.image_image]
    rfl
  obtain ⟨T2, f2, h2⟩ := exists_finite_fixing_subset_of_mem_nhds_one (o0.mem_nhds (one_mem _))
  refine ⟨(fun z => (μ z : X.Ω)) '' T0 ∪ (fun z : CrossedProductExtension.Fx C.π => Θ z) '' T1 ∪ X.c '' T2, ((f0.image _).union (f1.image _)).union (f2.image _), fun s hs => ?_⟩
  rw [mem_Fx_iff_forall_apply_eq] at hs
  obtain ⟨e', m', r'⟩ := h2 (X.res s) fun a m => X.c.injective ((c_res_eq_apply_c s a).trans (hs _ (.inr ⟨a, m, rfl⟩)))
  let θ : CrossedProductExtension.Fx C.π →+* X.Ω := Θ.toRingHom.comp (algebraMap _ _)
  have sa := h0 X.Ω ((θ.comp (C.Φ e').toRingHom).comp (algebraMap _ _)) ((s.toRingEquiv.toRingHom.comp θ).comp (algebraMap _ _))
    (fun a => by
      change Θ (C.Φ e' (C.cs a)) = s (Θ (C.cs a))
      rw [cs, tc, tc, r', c_res_eq_apply_c])
    fun z m => by
      change Θ (C.Φ e' (algebraMap _ _ z)) = s (Θ (algebraMap _ _ z))
      rw [(m2_mem _).1 m' _ ⟨z, m, rfl⟩, t1, hs _ (.inl (.inl ⟨z, m, rfl⟩))]
      exact t1 z
  replace sa : ∀ z, (μ (C.a e' z) : X.Ω) = s (μ z) := fun z => by
    have : Θ (C.Φ e' (algebraMap _ _ z)) = s (Θ (algebraMap _ _ z)) := DFunLike.congr_fun sa z
    rw [ov, t1] at this
    exact (t1 _).symm.trans this
  have : IsAlgClosure (CrossedProductExtension.Fx C.π) (AlgebraicClosure C.M) := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := C.M) _⟩
  let s' := IsAlgClosure.equivOfEquiv (AlgebraicClosure C.M) (AlgebraicClosure C.M) (C.Φ e' : CrossedProductExtension.Fx C.π ≃+* CrossedProductExtension.Fx C.π)
  have hs' : ∀ z : CrossedProductExtension.Fx C.π, s' z = C.Φ e' z := fun z => IsAlgClosure.equivOfEquiv_algebraMap _ _ _ z
  let γ0 : ClassGroupPTorsion.GaM C.M := { s'.symm.trans (Θ.trans (s.toRingEquiv.trans Θ.symm)) with
    commutes' := fun w => by
      obtain ⟨v, rfl⟩ := (C.a e').surjective w
      have : s'.symm (algebraMap _ _ (C.a e' v)) = algebraMap _ _ v :=
        s'.symm_apply_eq.2 ((congrArg Subtype.val (ov e' v)).symm.trans (hs' (algebraMap _ _ v)).symm)
      change Θ.symm (s (Θ (s'.symm _))) = _
      rw [this, t1, ← sa, ← t1, Θ.symm_apply_apply] }
  have he : ∀ z : CrossedProductExtension.Fx C.π, Θ (C.Φ (ι (C.π γ0) * e') z) = s (Θ z) := fun z => by
    rw [map_mul, RingAut.mul_apply, ga, ← hs']
    change Θ (Θ.symm (s (Θ (s'.symm _)))) = _
    rw [Θ.apply_symm_apply, s'.symm_apply_apply]
  generalize ι (C.π γ0) * e' = e at he
  refine ⟨e, h1 e fun z m => Subtype.ext (Θ.injective ((he z).trans (hs _ (.inl (.inr ⟨z, m, rfl⟩))))),
    AlgEquiv.ext fun a => X.c.injective (by rw [c_res_eq_apply_c, ← tc, ← cs, he, tc]), fun γ m => ?_⟩
  have n : s * γ * s⁻¹ ∈ X.PointwiseFixingSubgroup L := mem_Fx_iff_forall_apply_eq.2 fun x k => by
    obtain ⟨v, r⟩ := (μ.surjective.comp (C.a e').surjective) ⟨x, k⟩
    obtain rfl : s (μ v) = x := (sa v).symm.trans (congrArg Subtype.val r)
    rw [← AlgEquiv.mul_apply, inv_mul_cancel_right, AlgEquiv.mul_apply, mem_Fx_iff_forall_apply_eq.1 m _ (μ v).2]
  refine ⟨n, eq_mul_inv_of_mul_eq (inj (RingEquiv.ext fun z => Subtype.ext (Θ.injective ?_)))⟩
  rw [map_mul, map_mul C.Φ, RingAut.mul_apply, RingAut.mul_apply, key _ n, he, he, key _ m, ← AlgEquiv.mul_apply, inv_mul_cancel_right, AlgEquiv.mul_apply]
end ProPGrothendieck.SurfaceActionWeightCriterion
