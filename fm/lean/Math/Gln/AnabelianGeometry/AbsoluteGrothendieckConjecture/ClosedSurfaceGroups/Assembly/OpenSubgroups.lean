import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.StableClasses.ConjugatorsNearOne
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.FormMultiplier
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Restriction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CuspFormNondegeneracy.HeisenbergMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.OpenSubgroupType.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.Tripod
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Coboundary.ProcyclicOpenIntersection

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.InertiaProjectiveLifting AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂ AbsoluteGrothendieck.ClosedSurfaceGroups.StableClasses
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_maxCyc_generator_inf_open {H0 H1 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ : H0 →* MulAut F) {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hC : ClosedSurfaceGroupHypotheses p ρ a b)
    (V : Subgroup F) (hV : IsOpen (V : Set F)) (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p))) (h : H1 ≤ H0)
    (ρ1 : H1 →* MulAut V) (hρ1 : ∀ (σ : H1) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h σ.2⟩ v)
    (c : F) (hc : MaxCyc c) : ∃ y : V, Cyc (y : F) = Cyc c ⊓ V ∧ MaxCyc y ∧
      (OpenKeepsCyclicClass p ρ c → OpenKeepsCyclicClass p ρ1 y) ∧ (OpenActsByCyclotomicOnClass p ρ1 y → OpenActsByCyclotomicOnClass p ρ c) ∧ (AtCusp p ρ c → AtCusp p ρ1 y) := by
  classical
  have hP : ProP p F := hC.1.2.2.1
  have hA : isJointlyContinuousAction p H0 F ρ := hC.1.2.2.2.2.1
  have hS := hC.2.1
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
  have : Finite (F ⧸ V) := V.quotient_finite_of_isOpen hV
  have hex : ∃ n, 0 < n ∧ c ^ n ∈ V := by
    obtain ⟨n, h1, -, h2⟩ := V.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite c
    exact ⟨n, h1, h2⟩
  obtain ⟨n, hn0, hnV, hmin⟩ : ∃ n, 0 < n ∧ c ^ n ∈ V ∧ ∀ m, 0 < m → m < n → c ^ m ∉ V :=
    ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
      fun m h1 h2 h3 => Nat.find_min hex h2 ⟨h1, h3⟩⟩
  have hy := AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂.cyc_pow_eq_cyc_inf hV hn0 hnV hmin
  have htor := (AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.procyclicSubgroupProperties_holds p).1 F g a b hP hS
  have hy1 : c ^ n ≠ 1 := fun h => hc.1 (htor c n hn0 h)
  have hyc : c ^ n ∈ Cyc c := (Cyc c).pow_mem (grp_self c) n
  obtain ⟨e, he, he1, hem, hinj⟩ := exists_padic_power_hom_injective p hP hC.1.2.2.2.1 c
  have hmax : MaxCyc (⟨c ^ n, hnV⟩ : V) := by
    refine ⟨fun h => hy1 (congrArg Subtype.val h), fun c' hc' => cyc_le_cyc_of_mem (mem_cyc_of_coe_mem_cyc _ _ ?_)⟩
    have h1 : c ^ n ∈ Cyc (c' : F) := grp_map_mem V.subtype continuous_subtype_val (hc' (grp_self _))
    have h2 := grp_cyc_comm (grp_self (c' : F)) h1
    show (c' : F) ∈ Cyc (c ^ n)
    rw [hy]
    refine ⟨mem_cyc_of_conj_mem_cyc_of_maxCyc p hP hS hc hy1 hyc ?_, c'.2⟩
    rw [h2, mul_inv_cancel_right]; exact hyc
  refine ⟨⟨c ^ n, hnV⟩, hy, hmax, ?_, ?_, fun hz => Top.atCusp_res p ρ hA c hz V _ hy h ρ1 hρ1⟩
  · rintro ⟨H, hHo, -, hk⟩
    subst he1
    obtain ⟨H', h1, -, h3⟩ := cs_loc p ρ hC.1.2.1 hA e he (grp_self _)
      (cs_norm p hP hS e he hc hc.1 (grp_self _)) V.normalCore V.normalCore_normal (cs_core V hV)
    refine ⟨H ⊓ H' ⊓ H1, (hHo.inter h1).inter hH1, inf_le_right, fun σ hσ => ?_⟩
    obtain ⟨t, ht⟩ := hk ⟨σ, h σ.2⟩ hσ.1.1
    obtain ⟨u, hu⟩ := CuspWeights.cyc_range p e he t _ (ht ▸ grp_self _)
    obtain ⟨s, hs, hu⟩ := (h3 ⟨σ, h σ.2⟩ hσ.1.2).2 t u hu
    have hsV : s ∈ V := V.normalCore_le hs
    have hm := maxCyc_action p (isAction_restrict_subgroup p ρ1 hρ1 hA) σ hmax
    have hle : Cyc (ρ1 σ ⟨_, hnV⟩) ≤ Cyc ((⟨s, hsV⟩ : V) * ⟨_, hnV⟩ * (⟨s, hsV⟩ : V)⁻¹) := by
      refine cyc_le_cyc_of_mem (mem_cyc_of_coe_mem_cyc _ _ ?_)
      have h4 : ((ρ1 σ ⟨_, hnV⟩ : V) : F) = s * e (Multiplicative.ofAdd u) ^ n * s⁻¹ := by
        rw [hρ1, map_pow, hu, conj_pow]
      have h5 : e (Multiplicative.ofAdd u) ^ n ∈ Cyc (e (Multiplicative.ofAdd 1) ^ n) := by
        rw [hy]
        refine ⟨(Cyc _).pow_mem (padicInt_hom_mem_cyc p e he _) n, ?_⟩
        have h6 := V.mul_mem (V.mul_mem (V.inv_mem hsV) (ρ1 σ ⟨_, hnV⟩).2) hsV
        rw [h4] at h6
        rwa [show s⁻¹ * (s * e (Multiplicative.ofAdd u) ^ n * s⁻¹) * s = e (Multiplicative.ofAdd u) ^ n by
          simp [mul_assoc]] at h6
      rw [h4]
      exact conj_mem_cyc_conj_of_mem₂ s h5
    exact ⟨⟨s, hsV⟩, le_antisymm hle (hm.2 _ hle)⟩
  · rintro ⟨e1, he1c, he11, H, hHo, hH1', hχ⟩
    refine ⟨e, he, he1, H, hHo, hH1'.trans h, fun σ hσ => ?_⟩
    obtain ⟨s, hs⟩ := hχ ⟨σ, hH1' hσ⟩ hσ
    have hext := padicInt_hom_ext_one p (V.subtype.comp e1) (e.comp (padicMulHom p n))
      (continuous_subtype_val.comp he1c) (he.comp (padicMulHom_cont p n)) (by
        simp only [MonoidHom.comp_apply, he11, padicMulHom_apply₂, toAdd_ofAdd, Subgroup.subtype_apply]
        rw [← nsmul_eq_mul, ofAdd_nsmul, map_pow, he1])
    have h1 := congrArg Subtype.val hs
    rw [hρ1] at h1
    have h2 : ((s : F)⁻¹ * ρ σ c * (s : F)⁻¹⁻¹) ^ n =
        e (Multiplicative.ofAdd ((n : ℤ_[p]) * inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) := by
      rw [conj_pow, ← map_pow]
      have h3 := hext (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)))
      simp only [MonoidHom.comp_apply, padicMulHom_apply₂, toAdd_ofAdd, Subgroup.subtype_apply] at h3
      rw [← h3]
      have h4 : ρ σ (c ^ n) = s * e1 (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) * (s : F)⁻¹ := h1
      rw [h4]; group
    have hm := maxCyc_conj_of_maxCyc (s : F)⁻¹ (maxCyc_action p hA σ hc)
    have h5 := (AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.procyclicSubgroupProperties_holds p).2.2.2.2.1 F g a b hP hS c _ 1 _ hc hm
      (fun h => hm.1 (htor _ n hn0 h)) (by rw [h2]; exact (hem _).2 ⟨_, rfl⟩)
      (by rw [one_mul, inv_one, mul_one]; exact (Cyc _).pow_mem (grp_self _) n)
    rw [one_mul, inv_one, mul_one] at h5
    obtain ⟨u, hu⟩ := (hem ((s : F)⁻¹ * ρ σ c * (s : F)⁻¹⁻¹)).1 (by rw [h5]; exact grp_self _)
    rw [← hu, ← map_pow, ← ofAdd_toAdd u, ← ofAdd_nsmul, nsmul_eq_mul] at h2
    have h6 := mul_left_cancel₀ (Nat.cast_ne_zero.2 hn0.ne')
      (Multiplicative.ofAdd.injective (hinj hc.1 h2))
    refine ⟨s, ?_⟩
    rw [← h6, ofAdd_toAdd, hu]
    group

theorem hypothesesPassToOpen_holds : HypothesesPassToOpen p := by
  intro H0 F _ _ _ _ _ _ ρ g a b hC V hV
  obtain ⟨hG, hS, hH2⟩ := id hC
  obtain ⟨g1, a1, b1, hS1⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hG.2.2.1 hG.2.2.2.1 V hV
  obtain ⟨Ph, _, _, _, _, _, _, gen, pr, ρt, e, hLS⟩ :=
    special_lift_exists p H0 F ρ g a b hG.2.1 hG.2.2.1 hS hG.2.2.2.2.1 hH2
  obtain ⟨H1, hH1o, h10, hK, hom⟩ :=
    AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_h2g p H0 F ρ hG Ph g gen pr ρt e hLS V hV g1 a1 b1 hS1
  have hρ1 : ∀ (σ : H1) (v : V), ((restrictedActionHom p V ρ H1 h10 hK σ v : V) : F) = ρ ⟨σ, h10 σ.2⟩ v :=
    fun _ _ => rfl
  have hST := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.BetaCaseModular.surf_top p V a1 b1 hS1
  refine ⟨H1, h10, restrictedActionHom p V ρ H1 h10 hK, g1, _, _, hρ1, ⟨⟨hG.1, hH1o, proP_subgroup_of_isOpen p hG.2.2.1 hV,
    ⟨g1, _, _, hST⟩, isAction_restrict_subgroup p _ hρ1 hG.2.2.2.2.1, restriction_g1 p _ hρ1 hV hH1o hG.2.2.2.2.2⟩, hST, ?_⟩,
    weightsZeroOne_restrict_open p _ hρ1 hV, exists_maxCyc_generator_inf_open p ρ hC V hV hH1o h10 _ hρ1⟩
  intro σ l l' hl hl'
  obtain ⟨L, hL, hLv⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupMarkedType.exists_isHom_extend_of_isHom_top p V l hl
  obtain ⟨L', hL', hLv'⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupMarkedType.exists_isHom_extend_of_isHom_top p V l' hl'
  have h := hom ⟨σ, h10 σ.2⟩ σ.2 L L' hL hL'
  unfold om at h ⊢
  simp only [← hρ1, hLv, hLv'] at h
  exact h
end
end AbsoluteGrothendieck.ClosedSurfaceGroups.Top
