import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.Assembly.Rank

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.T0 AbsoluteGrothendieck.UniformWeightSurfaceGroups Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem as_surf_equiv {F F' : Type} [Group F] [TopologicalSpace F] [Group F'] [TopologicalSpace F']
    {U : Subgroup F} {U' : Subgroup F'} (e : U ≃* U') (h1 : Continuous e) (h2 : Continuous e.symm) {g : ℕ}
    {a b : Fin g → U} (h : SurfSys p U g a b) : SurfSys p U' g (fun i => e (a i)) fun i => e (b i) := by
  refine ⟨h.1, ?_, fun P _ _ hP α β hr => ?_⟩
  · have h0 := congrArg e h.2.1
    rw [map_list_prod, List.map_ofFn, map_one] at h0
    simpa [Function.comp_def] using h0
  · obtain ⟨t, ⟨k1, k2, k3⟩, k4⟩ := h.2.2 P hP α β hr
    refine ⟨t.comp e.symm.toMonoidHom, ⟨k1.comp_continuous h2, fun i => by simp [k2], fun i => by simp [k3]⟩, ?_⟩
    rintro t' ⟨j1, j2, j3⟩
    have := k4 (t'.comp e.toMonoidHom) ⟨j1.comp_continuous h1, j2, j3⟩
    rw [← this]
    ext y
    simp

theorem as_neg {s : ℤ → ℕ} (hf : {k | s k ≠ 0}.Finite) (h : ∃ k : ℤ, k < 0 ∧ s k ≠ 0) : 1 ≤ neg s := by
  obtain ⟨k, hk, hs⟩ := h
  have hfin : (Function.support fun k : ℤ => if k < 0 then s k else 0).Finite :=
    hf.subset fun j hj => by
      intro h0
      apply hj
      simp [h0]
  have := single_le_finsum k hfin fun j => Nat.zero_le _
  rw [if_pos hk] at this
  exact le_trans (Nat.one_le_iff_ne_zero.2 hs) this

theorem exists_extension_of_quotient_hom {F : Type} [Group F] [TopologicalSpace F] {V N : Subgroup F} (l : V → ℤ_[p])
    (hNV : N ≤ V) (h : UniformWeights.IsContinuousHomKilling p ⊤ (N.subgroupOf V) l) :
    ∃ l' : F → ℤ_[p], UniformWeights.IsContinuousHomKilling p V N l' ∧ ∀ v : V, l' v = l v := by
  classical
  have e : ∀ v : V, (fun y : F => if hy : y ∈ V then l ⟨y, hy⟩ else 0) v = l v := fun v => dif_pos v.2
  refine ⟨fun y : F => if hy : y ∈ V then l ⟨y, hy⟩ else 0, ⟨⟨?_, fun y hy z hz => ?_⟩, fun y hy => ?_⟩, e⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous l := by simpa using h.1.1
    exact this.congr fun v => (e v).symm
  · exact (e (⟨y, hy⟩ * ⟨z, hz⟩)).trans ((h.1.2 _ (Subgroup.mem_top _) _ (Subgroup.mem_top _)).trans
      (by rw [← e ⟨y, hy⟩, ← e ⟨z, hz⟩]))
  · exact (e ⟨y, hNV hy⟩).trans (h.2 _ hy)

theorem demushkin_surfaceQuotientOfSplitting_of_groupProperty (hAct : Act_Cut p) (hDv : SemilinearDivisibilityOverGroupRing p) (hDiv : Div_Cut p) (hExp : Exp_Cut p) (hUp : Up_Cut p)
    (hGr : FirstGramMatrixNonorthogonalForms p) (hExt : Ext_Cut p) (hBB : HighFloorsToFiniteModules p) (hGrp : GroupProperty p) : DemushkinSurfaceQuotientOfSplitting p := by
  intro hSub hSym hTow hShap hSpl hPDQ H0 F _ _ _ _ _ _ ρ g a b s hH hNo hk V hV
  have hH' : UniformWeightSurfaceGroups.Hyp p ρ g a b s := hH
  obtain ⟨h1, -⟩ := hTow H0 F ρ g a b s hH' V hV
  obtain ⟨hT, h2⟩ := towerIndexPChains_holds p hTow H0 F ρ g a b s hH' V hV
  obtain ⟨i0, hL⟩ := hSpl H0 F ρ g a b s hH' hNo (as_neg (hSym H0 F ρ g a b s hH').1 hk) V hV
  choose L hL using hL
  have cj : ∀ v ∈ V, ∀ y : F, v * y * v⁻¹ ∈ V ↔ y ∈ V := fun v hv y => by
    rw [V.mul_mem_cancel_right (V.inv_mem hv), V.mul_mem_cancel_left hv]
  have hP : ProP p F := hH.1.2.2.1
  have hn : ∀ j, ∀ v ∈ V, ∀ y ∈ tow p ρ V j, v * y * v⁻¹ ∈ tow p ρ V j := fun j v hv => (h1 j).2.2.1 v (cj v hv)
  have hNle : ∀ i, TowerIntersection p ρ V ≤ tow p ρ V i := fun i => iInf_le _ i
  have hNn : ∀ v ∈ V, ∀ y ∈ TowerIntersection p ρ V, v * y * v⁻¹ ∈ TowerIntersection p ρ V := fun v hv y hy =>
    Subgroup.mem_iInf.2 fun i => hn i v hv y (hNle i hy)
  have act : ∀ (i : ℕ) (hi : i0 ≤ i) (X : Subgroup F), IsOpen (X : Set F) → tow p ρ V i ≤ X → X ≤ V →
      Nonempty (Act (L i hi) X) := fun i hi X hX k1 k2 =>
    hAct (as_cov p) H0 F ρ X _ (L i hi) hP hX (OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hP hH.1.2.2.2.1 X hX) (h1 i).1 k1
      (fun v hv => hn i v (k2 hv)) (fun v hv => ((h1 i).2.2.2.2 (L i hi)).2.2.2.1 v (k2 hv))
      (le_trans (by norm_num) (hL i hi).1)
  have rel0 : ∀ i, (tow p ρ V i).relIndex V ≠ 0 := fun i => by
    have := Subgroup.quotient_finite_of_isOpen _ (h1 i).1
    have := Subgroup.finiteIndex_of_finite_quotient (H := tow p ρ V i) (G := F)
    intro h0
    have := Subgroup.relIndex_mul_index (h2 i).1
    rw [h0, zero_mul] at this
    exact Subgroup.FiniteIndex.index_ne_zero this.symm
  obtain ⟨A0⟩ := act i0 le_rfl V hV (h2 i0).1 le_rfl
  obtain ⟨⟨c, hc⟩, l0, l0', hl0, hl0', hom0⟩ := hGr H0 F ρ V _ _ (L i0 le_rfl) A0 _ hP (h1 i0).1 (hNle i0)
    ((h1 i0).2.2.2.2 _).2.2.1 (hL i0 le_rfl)
  have gram : ∀ (i : ℕ) (hi : i0 ≤ i), Gram (L i hi) (TowerIntersection p ρ V) (2 * neg s * (tow p ρ V i).index)
      (c * (tow p ρ V i).relIndex V) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      obtain ⟨k, v', u, j1, j2, j3⟩ := hc
      exact ⟨k, v', u, j1, le_trans j2 (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (rel0 i0))), j3⟩
    | succ i hi ih =>
      have lo := (h1 i).2.1.le
      obtain ⟨A'⟩ := act (i + 1) (by omega) (tow p ρ V i) (h1 i).1 lo (h2 i).1
      obtain ⟨-, k2, -, -, k5⟩ := (h1 i).2.2.2.2 (L i hi)
      have := hUp hShap H0 F ρ _ _ (TowerIntersection p ρ V) (L i hi) (L (i + 1) (by omega)) A' _ _ hP (h1 i).1 (h1 (i + 1)).1
        (le_trans (by norm_num) (hL i hi).1) k2 (k5 _) (hNle _) (fun w hw => hNn w ((h2 i).1 hw))
        ((h1 (i + 1)).2.2.2.2 _).2.2.1 ih
      rwa [mul_assoc (2 * neg s), mul_comm (tow p ρ V i).index, Subgroup.relIndex_mul_index lo, mul_assoc c,
        mul_comm ((tow p ρ V i).relIndex V), Subgroup.relIndex_mul_relIndex _ _ _ lo (h2 i).1] at this
  have bb : BB p ((TowerIntersection p ρ V).subgroupOf V) c := by
    refine hBB H0 F ρ V _ (tow p ρ V) c hP hV (fun i => (h2 i).1) (hNle 0) hT ⟨i0, fun i hi => ?_⟩
    obtain ⟨A⟩ := act i hi V hV (h2 i).1 le_rfl
    obtain ⟨-, k2, k3, -⟩ := (h1 i).2.2.2.2 (L i hi)
    obtain ⟨j1, -, j3⟩ := rankDivisibilityLevel_holds p hDv hDiv H0 F ρ V _ _ (L i hi) A (floorCharacterOnSubgroupOf _ V) (h2 i).1 (hn i) k2 (hn (i + 1))
      (h2 i).2 (floorCharacterOnSubgroupOf_eq _ V)
    exact ⟨L i hi, A, hExt hExp H0 F ρ V _ _ (L i hi) A (floorCharacterOnSubgroupOf _ V) _ c (h2 i).1 (hNle i) (rel0 i) hNn k3
      (floorCharacterOnSubgroupOf_eq _ V) j1 j3 (hL i hi) (gram i hi)⟩
  obtain ⟨⟨g', a', b', hS'⟩, ⟨H1, ρ1, hH1, hR⟩, hall⟩ := hSub H0 F ρ g a b s hH' V hV
  obtain ⟨-, hV1⟩ := (hall H1 ρ1 hH1 hR).1 g' a' b' hS'
  have hcl : IsClosed (V : Set F) := V.isClosed_of_isOpen hV
  have : CompactSpace V := isCompact_iff_compactSpace.1 hcl.isCompact
  let e := (Subgroup.subgroupOfEquivOfLe (h2 i0).1).symm
  have ce : Continuous e := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
  have ce' : Continuous e.symm := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  have dn : ∀ l : F → ℤ_[p], UniformWeights.IsContinuousHomKilling p (tow p ρ V i0) (TowerIntersection p ρ V) l →
      UniformWeights.IsContinuousHomKilling p ((tow p ρ V i0).subgroupOf V) ((TowerIntersection p ρ V).subgroupOf V) fun v : V => l v := fun l hl =>
    ⟨⟨hl.1.1.comp continuous_subtype_val.continuousOn fun _ h => h, fun y hy z hz => hl.1.2 _ hy _ hz⟩,
      fun y hy => hl.2 _ hy⟩
  obtain ⟨⟨g2, Γ, _, _, _, _, _, _, π, a2, b2, hq, hs⟩, l, l', hl, hl', hom⟩ :=
    hGrp hPDQ V g' _ _ _ _ c hV1.1.2.2.1 hV1.2.1 hT
      (fun i h => (h1 i).2.1.ne (le_antisymm (h1 i).2.1.le fun y hy => by
        have : (⟨y, (h2 i).1 hy⟩ : V) ∈ (tow p ρ V i).subgroupOf V := hy
        exact h.ge this))
      (fun i => (h2 i).2) bb
      ⟨i0, _, _, _, _, _, as_surf_equiv p e ce ce' (L i0 le_rfl).sys, dn l0 hl0, dn l0' hl0', hom0⟩
  obtain ⟨m, hm, em⟩ := exists_extension_of_quotient_hom p l (hNle 0) hl
  obtain ⟨m', hm', em'⟩ := exists_extension_of_quotient_hom p l' (hNle 0) hl'
  refine ⟨⟨g2, Γ, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
    π.comp (Subgroup.topEquiv (G := V)).symm.toMonoidHom, a2, b2, ⟨hq.1.comp (Continuous.subtype_mk continuous_id _),
      hq.2.1.comp (Subgroup.topEquiv (G := V)).symm.surjective, fun v => hq.2.2 _⟩, hs⟩, g', a', b', m, m', hS', hm, hm', ?_⟩
  simpa [SecondMomentModules.om, em, em'] using hom

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
