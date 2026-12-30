import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.NonFreeness.NotAllFree

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.TowerNonFreeness
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem freeP_of_continuous_mulEquiv {F F' : Type} [Group F] [TopologicalSpace F] [Group F'] [TopologicalSpace F'] {V : Subgroup F}
    {V' : Subgroup F'} (e : V ≃* V') (h1 : Continuous e) (h2 : Continuous e.symm) (h : IsFreeProP p V) : IsFreeProP p V' := by
  obtain ⟨m, a, ha⟩ := h
  refine ⟨m, fun i => e (a i), fun P _ _ hP α => ?_⟩
  obtain ⟨t, ⟨t1, t2⟩, t3⟩ := ha P hP α
  refine ⟨t.comp e.symm.toMonoidHom, ⟨t1.comp_continuous h2, fun i => by simp [t2]⟩, fun t' ⟨s1, s2⟩ => ?_⟩
  rw [← t3 (t'.comp e.toMonoidHom) ⟨s1.comp_continuous h1, fun i => by simp [s2]⟩]
  ext v
  simp

theorem finiteDimensional_range_of_freeP {F Q : Type} [Group F] [TopologicalSpace F] [Group Q] [TopologicalSpace Q] (f : F →* Q)
    (hf : Continuous f) (hU : IsFreeProP p (⊤ : Subgroup F)) : FiniteDimensional (ZMod p) (locallyConstantHomsZMod p f.range) := by
  obtain ⟨m, a, ha⟩ := hU
  let j : (⊤ : Subgroup F) →* f.range := f.rangeRestrict.comp (⊤ : Subgroup F).subtype
  have hj : Continuous j := (hf.comp continuous_subtype_val).subtype_mk _
  let ev : locallyConstantHomsZMod p f.range →ₗ[ZMod p] (Fin m → ZMod p) :=
    { toFun := fun χ i => χ.1 (j (a i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective ev ((injective_iff_map_eq_zero _).2 fun χ hχ => ?_)
  let T : (⊤ : Subgroup F) →* Multiplicative (ZMod p) := MonoidHom.mk' (fun u => Multiplicative.ofAdd (χ.1 (j u)))
    fun u v => by rw [map_mul, χ.2.2, ofAdd_add]
  obtain ⟨t0, -, hu⟩ := ha (Multiplicative (ZMod p)) (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_zmod_pgroup p) fun _ => 1
  have h1 := hu T ⟨(χ.2.1.comp_continuous hj).comp Multiplicative.ofAdd, fun i =>
    congrArg Multiplicative.ofAdd (congrFun hχ i)⟩
  have h2 := hu 1 ⟨IsLocallyConstant.const 1, fun _ => rfl⟩
  ext ⟨_, u, rfl⟩
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun (h1.trans h2.symm) ⟨u, trivial⟩)

theorem unramifiedTowerNotFree_of_puncturedCurve (hB : PuncturedTowerCurve p) (hC : Core_Cut p) : UnramifiedTowerNotFree p := by
  intro X0 A0 T0 hU hT hFr
  obtain ⟨X, f, hf, hD, hN⟩ := exists_map_not_all_freeP hB hC T0 hU hT
  refine hN fun H hH hk => ?_
  have hDc : IsClosed (T0.D : Set X0.F) := T0.D_closed
  have : CompactSpace T0.D := isCompact_iff_compactSpace.1 hDc.isCompact
  have hle : H.map f ≤ T0.D := hD ▸ Subgroup.map_le_range f H
  have ho : IsOpen (((H.map f).subgroupOf T0.D : Subgroup T0.D) : Set T0.D) := by
    have h1 : IsClosed (f '' (H : Set X.F)ᶜ) := (hH.isClosed_compl.isCompact.image hf).isClosed
    convert (h1.preimage (continuous_subtype_val (p := (· ∈ T0.D)))).isOpen_compl using 1
    ext ⟨d, hd⟩
    obtain ⟨y, rfl⟩ : d ∈ f.range := hD ▸ hd
    constructor
    · rintro ⟨v, hv, e⟩ ⟨v', hv', e'⟩
      refine hv' ?_
      have h2 : v⁻¹ * v' ∈ H := hk (by
        rw [MonoidHom.mem_ker, map_mul, map_inv, show f v = f y from e, show f v' = f y from e', inv_mul_cancel])
      simpa using H.mul_mem hv h2
    · intro h2
      by_contra h3
      exact h2 ⟨y, fun h4 => h3 ⟨y, h4, rfl⟩, rfl⟩
  have h5 := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p T0.D (AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction.proP_subgroup_of_proP p X0.proP T0.D) hFr _ ho
  refine freeP_of_continuous_mulEquiv ((Subgroup.subgroupOfEquivOfLe hle).trans Subgroup.topEquiv.symm) ?_ ?_ h5
  · exact ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  · exact ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

theorem unramifiedTowerGroupOpen_of_puncturedCurve (hB : PuncturedTowerCurve p) (hC : Core_Cut p) : OpenGroupStatement p := by
  intro X0 A0 g a b T0 hS hU hT
  by_contra hno
  obtain ⟨X, f, hf, hD, -⟩ := exists_map_not_all_freeP hB hC T0 hU hT
  exact unramifiedTowerNotFree_of_puncturedCurve hB hC X0 A0 T0 hU hT (AbsoluteGrothendieck.ProPTreeDecomposition.Top.freenessStep_holds p X0.F g a b X0.proP hS T0.D T0.D_closed hno
    (hD ▸ finiteDimensional_range_of_freeP f hf X.hyp.1.2.2.2.1))

end
end AbsoluteGrothendieck.UnramifiedTowerOpen.TowerNonFreeness
