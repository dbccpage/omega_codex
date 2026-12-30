import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Assembly.FixedHomomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Assembly.NodeFamilyGraph
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Coboundary.TransferModP
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.GenusZeroStructure.NodeWeightClass

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
  AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProPTreeDecomposition.Top MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem tree_hypothesis_of_stable_maxCyc (hST : StableClassMemClosed p) (hSC : ElementHasWeightClosed p) (hO : WeightsOrthogonalOfSumNeOne₂ p) {H0 : Subgroup (padicInertiaSubgroup p)}
    {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F} {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)}
    (hC : ClosedSurfaceGroupHypotheses p ρ a b) {c : F} (hc : MaxCyc c) (hk : OpenKeepsCyclicClass p ρ c) :
    orthogonalProcyclicHypotheses p g a b (fun _ : Fin 1 => c) := by
  obtain ⟨w, hw⟩ := (hSC H0 F ρ g a b hC).1 c (hST H0 F ρ g a b hC c hc hk) hc.1 c (self_mem_cyc₃ c)
  exact ⟨hC.1.2.2.1, hC.2.1, fun _ => hc, fun i j h => absurd (Subsingleton.elim i j) h,
    fun W hW hWo g' a' b' hS _ _ y y' hy hy' =>
      hO H0 F ρ g a b hC c c w w hw hw (by omega) W hW hWo g' a' b' hS y y' hy hy'⟩

theorem chi0_of (hST : StableClassMemClosed p) (hSC : ElementHasWeightClosed p) (hO : WeightsOrthogonalOfSumNeOne₂ p) (hG : StableClassGraphOfGroups p)
    (hSE : SectionKeepingCuspClasses p) : PrimitiveStableClassCyclotomic p := by
  intro H0 F _ _ _ _ _ _ ρ g a b hC c hc hk hpr
  have hP : ProP p F := hC.1.2.2.1
  have hA : isJointlyContinuousAction p H0 F ρ := hC.1.2.2.2.2.1
  obtain ⟨r, D, o, t, u, u', gv, nv, α, β, y, hGr, -, hD, hX⟩ :=
    hG H0 F ρ g a b hC 1 _ one_pos (tree_hypothesis_of_stable_maxCyc p hST hSC hO hC hc hk) (fun _ => hk)
  obtain ⟨l, hl, hld⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.Top.existsOrthogonalFamily_holds₂ p F hP ⊤ isOpen_univ g a b hC.2.1 c trivial
  have h0 := hX 0 hpr l ⟨hl, hld⟩
  choose H1 h1 f ρ1 hH1 hT _ hkv using fun v => hSE H0 F ρ g a b hC 1 _ (D v) _ _ (α v) (β v) (y v)
    (hGr.1 v).1 (hGr.1 v).2 (fun _ => ⟨hc, hk⟩) (hGr.2.2.2.1 v) (hD v).1 (hD v).2
  choose H2 hH2 h21 hk2 using hkv
  obtain ⟨m, hm, hmc⟩ := hpr
  obtain ⟨l', hl', hl'm⟩ := exists_padicHom_lift_of_homP p hC.2.1 (l' := m)
    ⟨hm.1.comp_continuous continuous_subtype_val, fun x _ y _ => hm.2 x y⟩
  have hl'c : l' c ≠ 0 := fun h => hmc (by rw [← hl'm c trivial, h, map_zero])
  obtain ⟨e, he, he1, hem⟩ := exists_padicInt_hom_range_cyc p hP c
  obtain ⟨H3, hH3, h30, hk3⟩ := hk
  refine ⟨e, he, he1, H3 ⊓ ((⨅ v, H1 v) ⊓ ⨅ v, ⨅ i, H2 v i), ?_, inf_le_left.trans h30, fun σ hσ => ?_⟩
  · simp only [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact hH3.inter ((isOpen_iInter_of_finite hH1).inter
      (isOpen_iInter_of_finite fun v => isOpen_iInter_of_finite (hH2 v)))
  have hs1 : ∀ v, (σ : padicInertiaSubgroup p) ∈ H1 v := Subgroup.mem_iInf.1 hσ.2.1
  have hρ := continuous_action_mulAut p hA σ
  have hfix := hom_apply_aut_eq_of_keeps_cells p hP hC.2.1 hGr (o 0) (fun _ => hc) hl h0 (ρ σ) hρ (fun v => f v ⟨σ, hs1 v⟩)
    (fun v d hd => by
      have := (hT v).2.2 ⟨σ, hs1 v⟩ ⟨d, hd⟩
      exact this ▸ (ρ1 v ⟨σ, hs1 v⟩ ⟨d, hd⟩).2)
    (fun v i => by
      obtain ⟨s, hs⟩ := hk2 v i ⟨σ, hs1 v⟩ (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hσ.2.2 v) i)
      have : CompactSpace (D v) := isCompact_iff_compactSpace.1 (hGr.1 v).1.isCompact
      have h5 := congrArg (Subgroup.map (D v).subtype) hs
      rw [← grp_cyc_map _ continuous_subtype_val, ← grp_cyc_map _ continuous_subtype_val] at h5
      have h6 := (hT v).2.2 ⟨σ, hs1 v⟩ (y v i)
      refine ⟨s, s.2, ?_⟩
      rw [← h6]
      exact h5)
  obtain ⟨s, hs⟩ := hk3 σ hσ.1
  have h7 := conj_mem_cyc_conj_of_mem₂ s⁻¹ (hs ▸ self_mem_cyc₃ (ρ σ c))
  rw [show s⁻¹ * (s * c * s⁻¹) * s⁻¹⁻¹ = c by group] at h7
  obtain ⟨x, hx⟩ := (hem _).1 h7
  have hx' : ρ σ c = s * e x * s⁻¹ := by rw [hx]; group
  have hl2 : IsHom p ⊤ (fun z => l' (ρ σ z)) :=
    ⟨hl'.1.comp hρ.continuousOn (fun _ _ => trivial), fun x _ y _ => by
      simp only [map_mul, isHom_top_map_mul₂ p hl']⟩
  have h8 := hC.2.2 σ l l' hl hl'
  rw [funext hfix, hld _ hl2, hld _ hl', hx', isHom_top_map_mul₂ p hl', isHom_top_map_mul₂ p hl', isHom_top_map_inv₂ p hl',
    ← ofAdd_toAdd x, AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure.z0_e_lin p hl' e he, he1] at h8
  have h9 : Multiplicative.toAdd x = cyclotomicCharPadicInt₃ p σ := mul_right_cancel₀ hl'c (by linear_combination h8)
  refine ⟨s, ?_⟩
  rw [hx', ← ofAdd_toAdd x, h9]

theorem stableClassCyclotomic_of_primitive (hPR : PrimitivityStatement p) (hR : HypothesesPassToOpen p) (h0 : PrimitiveStableClassCyclotomic p) : StableClassCyclotomic p := by
  intro H0 F _ _ _ _ _ _ ρ g a b hC c hc hk
  obtain ⟨W, -, hWo, hW⟩ := hPR F g a b 1 (fun _ => c) hC.1.2.2.1 hC.2.1 (fun _ => hc.1)
  have : CompactSpace W := isCompact_iff_compactSpace.1 (W.isClosed_of_isOpen hWo).isCompact
  obtain ⟨H1, h, ρ1, g', a', b', -, hC1, -, hy⟩ := hR H0 F ρ g a b hC W hWo
  obtain ⟨y, hyc, hym, hyk, hyx, -⟩ := hy c hc
  obtain ⟨l, hl, hly⟩ := hW 0 y ⟨1, by simpa using hyc⟩
  exact hyx (h0 H1 W ρ1 g' a' b' hC1 y hym (hyk hk)
    ⟨fun x => l x, ⟨hl.1, fun x y => hl.2 x x.2 y y.2⟩, hly⟩)

theorem z1c_of (hF : FinitelyManyStableClasses p) (hCH : StableClassCyclotomic p) (hW : CyclotomicActionWeightOne p) (hO : WeightsOrthogonalOfSumNeOne₂ p)
    (hG : StableClassGraphOfGroups p) (hGA : GaloisActionOnVertexGroup p) (hL : HomExtendsToOpenSubgroup p) (hSE : SectionKeepingCuspClasses p) (hMV : MayerVietorisClosed p) :
    ClosedGraphOfGroupsTheorem p := by
  intro H0 F _ _ _ _ _ _ ρ g a b hG1 hS hH ⟨d0, hd0, hd1⟩
  have hC : ClosedSurfaceGroupHypotheses p ρ a b := ⟨hG1, hS, hH⟩
  obtain ⟨k0, c0, hc0, hZ⟩ := hF H0 F ρ g a b hC
  obtain ⟨m, κ, -, hpw, hall⟩ := exists_noncuspidal_nonconjugate_subfamily (Fin.elim0 : Fin 0 → F) c0
  have hZ' : ∀ d ∈ GaloisEigenclassElements p ρ, d ≠ 1 → d ∈ Cusp fun j => c0 (κ j) := by
    intro d hd h1
    rcases hZ hd with ⟨i, s, h⟩ | h
    · rcases hall i with ⟨j, -⟩ | ⟨j, h2⟩
      · exact j.elim0
      · exact mem_cusp_of_conjCyc j h2 h
    · exact absurd h h1
  obtain ⟨j0, -⟩ := hZ' d0 hd0 hd1
  have hm : 0 < m := j0.pos
  have hZz : GaloisEigenclassElements p ρ ⊆ Cusp fun j => c0 (κ j) := fun d hd => by
    by_cases h1 : d = 1
    · exact ⟨j0, 1, by rw [h1]; exact (Cyc _).one_mem⟩
    · exact hZ' d hd h1
  have hχ := fun j => hCH H0 F ρ g a b hC _ (hc0 (κ j)).1 (hc0 (κ j)).2
  have hw := fun j => hW H0 F ρ g a b hC _ (hc0 (κ j)).1 (hχ j)
  have hK : orthogonalProcyclicHypotheses p g a b fun j => c0 (κ j) := ⟨hG1.2.2.1, hS, fun j => (hc0 _).1, hpw,
    fun W hWn hWo g' a' b' hS' i j y y' hy hy' =>
      hO H0 F ρ g a b hC _ _ 1 1 (hw i) (hw j) (by omega) W hWn hWo g' a' b' hS' y y' hy hy'⟩
  obtain ⟨r, D, o, t, u, u', gv, nv, α, β, y, hGr, -, hD, -⟩ :=
    hG H0 F ρ g a b hC m _ hm hK (fun j => (hc0 _).2)
  have hv := fun v => hGA hL hSE H0 F ρ g a b hC m _ (D v) _ _ (α v) (β v) (y v) (hGr.1 v).1
    (hGr.1 v).2 (fun j => ⟨(hc0 _).1, hχ j⟩) (hGr.2.2.2.1 v) (hD v).1 (hD v).2
  refine ⟨m, r, _, D, o, t, u, u', gv, nv, α, β, y, hGr, hm, orthogonal_procyclic_sharp_count p F g a b m _ hK, hZz,
    fun j => ⟨(hc0 _).1, hw j⟩, fun v => ?_, fun h0 => ?_⟩
  · obtain ⟨H1, h, f, ρ1, h1, h2, h3, h4⟩ := hv v
    exact ⟨H1, h, f, ρ1, h1, h2, h3 hZz, h4⟩
  · refine hMV H0 F ρ g a b hG1 hS hH m r _ D o t u u' gv nv α β y hGr hm (fun j => (hc0 _).1) fun v => ?_
    obtain ⟨H1, h, f, ρ1, h1, h2, -⟩ := hv v
    exact ⟨H1, h, f, ρ1, h1, h2, Or.inl (h0 v)⟩

theorem conditionDAtNode_of_closedSurfaceGroupTheorem (hR : HypothesesPassToOpen p) (hHT : HodgeTateProperty p) : ConditionDOfWAtNode p := by
  intro H0 F _ _ _ _ _ _ ρ g a b hG1 hS hH hW z hz hc V hV
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hV).isCompact
  obtain ⟨H1, h10, ρ1, g', a', b', hρ1, hC1, hW1, hy⟩ := hR H0 F ρ g a b ⟨hG1, hS, hH⟩ V hV
  obtain ⟨y, -, hym, -, -, hya⟩ := hy z hz
  obtain ⟨H, hHo, hH1, hf⟩ := hHT H1 V ρ1 g' a' b' hC1 (hW1 hW) y hym (hya hc)
  have hin : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ u : F, u ∈ V → ρ σ u ∈ V := by
    intro σ hσ u hu
    have h2 : ((ρ1 ⟨σ, hH1 hσ⟩ ⟨u, hu⟩ : V) : F) = ρ σ u := hρ1 ⟨σ, hH1 hσ⟩ ⟨u, hu⟩
    rw [← h2]
    exact (ρ1 ⟨σ, hH1 hσ⟩ ⟨u, hu⟩).2
  refine ⟨H, hHo, hH1.trans h10, fun σ hσ u => ⟨fun hu => ?_, hin σ hσ u⟩, fun f hfp => ?_⟩
  · have h3 := hin σ⁻¹ (by simpa using H.inv_mem hσ) _ hu
    simpa using h3
  · obtain ⟨k, cc, ψ, kk, hψ, hsum⟩ := hf f hfp
    refine ⟨k, cc, ψ, kk, fun i => ⟨(hψ i).1, fun σ hσ v hv => ?_⟩, hsum⟩
    have h4 := (hψ i).2 ⟨σ, hH1 hσ⟩ hσ v
    have h5 : ρ1 ⟨σ, hH1 hσ⟩ v = ⟨ρ σ (v : F), hv⟩ := Subtype.ext (hρ1 _ _)
    rw [h5] at h4
    exact h4
end
end AbsoluteGrothendieck.ClosedSurfaceGroups.Top
