import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.MarkedGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.CuspConjugators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.Malnormality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Restriction.Main

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CycleJets
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

omit [TotallyDisconnectedSpace F] in
theorem cyc_conj_eq_map (t z : F) : Cyc (t * z * t⁻¹) = (Cyc z).map (MulAut.conj t).toMonoidHom :=
  grp_cyc_map (MulAut.conj t).toMonoidHom ((continuous_const.mul continuous_id).mul continuous_const) z

omit [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem cyc_rad {n : ℕ} (x : Fin n → F) (t : F) (c : Fin n) : Cyc (t * x c * t⁻¹) ≤ Rad x :=
  Subgroup.topologicalClosure_mono (Subgroup.zpowers_le.2
    (Subgroup.normalClosure_normal.conj_mem _ (Subgroup.subset_normalClosure (Set.mem_range_self c)) t))

omit [TotallyDisconnectedSpace F] in
theorem mem_of_mem_rad_of_conj_cusps_mem {n m : ℕ} (x : Fin n → F) (V : Subgroup F) (hVo : IsOpen (V : Set F)) (hN : Rad x ≤ V)
    (y : Fin m → V) (hC : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf x V y) (K : Subgroup V) (hK : IsClosed (K : Set V))
    (hy : ∀ (e : Fin m) (v : V), v * y e * v⁻¹ ∈ K) (v : V) (hv : (v : F) ∈ Rad x) : v ∈ K := by
  have : CompactSpace V := isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ hVo).isCompact
  have hc : IsClosed ((K.map V.subtype : Subgroup F) : Set F) := (hK.isCompact.image continuous_subtype_val).isClosed
  have hle : Rad x ≤ K.map V.subtype := by
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun z hz => ?_) hc
    obtain ⟨_, ⟨c, rfl⟩, hcj⟩ := Group.mem_conjugatesOfSet_iff.1 hz
    obtain ⟨t, rfl⟩ := isConj_iff.1 hcj
    obtain ⟨e, w, hw, he⟩ := hC.2 c t
    have h1 : t * x c * t⁻¹ ∈ Cyc (t * x c * t⁻¹) ⊓ V := ⟨grp_self _, hN (cyc_rad x t c (grp_self _))⟩
    rw [he] at h1
    exact Subgroup.topologicalClosure_minimal _ 
      (Subgroup.zpowers_le.2 (Subgroup.mem_map_of_mem V.subtype (hy e ⟨w, hw⟩))) hc h1
  obtain ⟨w, hw, hwv⟩ := hle hv
  rwa [← (Subtype.ext hwv : w = v)]

theorem exists_cusps_galois_cyclotomic {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}
    (hyp : IsMarkedGroupWithoutWeights p H0 F ρ α β x) (hn : n = 1) (hA : ∀ i, AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρ (x i)) (V : Subgroup F) (hV : V.Normal)
    (hVo : IsOpen (V : Set F)) (hN : Rad x ≤ V) {g' m : ℕ} {α' β' : Fin g' → V} {y : Fin m → V}
    (hM : MarkSys p α' β' y) (hC : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf x V y) :
    ∃ (t : Fin m → F) (ey : Fin m → Multiplicative ℤ_[p] →* V) (H : Subgroup (padicInertiaSubgroup p)),
      (∀ c, Continuous (ey c)) ∧ (∀ c, ey c (Multiplicative.ofAdd 1) = y c) ∧ IsOpen (H : Set (padicInertiaSubgroup p)) ∧
      (Function.Injective fun c => (QuotientGroup.mk (t c) : F ⧸ V)) ∧ (∀ c, (y c : F) ∈ Rad x) ∧
      ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ c, ∃ v : V, (v : F) * t c = ρ σ (t c) ∧
        ρ σ (y c : F) = ((v * ey c (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) * v⁻¹ : V) : F) := by
  subst hn
  have hP : ProP p F := hyp.1.2.2.1
  have : CompactSpace V := isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ hVo).isCompact
  have hPV : ProP p V := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hP hVo
  choose e he he1 her using fun c : Fin 1 => exists_padicInt_hom_range_cyc p hP (x c)
  choose ey hey hey1 _ using fun c : Fin m => exists_padicInt_hom_range_cyc p hPV (y c)
  obtain ⟨H, hHo, -, hH⟩ := cuspConjugatorsInNormalSubgroup_of_markSys p ρ (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_main p) hyp.1.1 hyp.1.2.1 hP hyp.2.1
    hyp.1.2.2.2.2.1 hyp.2.2 e he he1 V hV hVo
  have ht0 : ∀ c, ∃ t : F, Cyc (y c : F) = Cyc (t * x 0 * t⁻¹) := by
    intro c
    obtain ⟨c', t, ht⟩ := hC.1 c
    rw [Subsingleton.elim c' 0, inf_eq_left.2 ((cyc_rad x t 0).trans hN)] at ht
    exact ⟨t, ht⟩
  choose t ht using ht0
  refine ⟨t, ey, H, hey, hey1, hHo, fun c c' hcc => ?_, fun c => cyc_rad x (t c) 0 (ht c ▸ grp_self _),
    fun σ hσ c => ?_⟩
  · by_contra hne
    have hs : t c' * (t c)⁻¹ ∈ V := hV.mem_comm (QuotientGroup.eq.1 hcc)
    refine not_conjCyc_cusp_of_ne p hyp.1.1 hM c c' hne ⟨⟨_, hs⟩, Subgroup.map_injective V.subtype_injective ?_⟩
    rw [← grp_cyc_map _ continuous_subtype_val, ← grp_cyc_map _ continuous_subtype_val]
    show Cyc (y c' : F) = Cyc (t c' * (t c)⁻¹ * y c * (t c' * (t c)⁻¹)⁻¹)
    rw [cyc_conj_eq_map (t c' * (t c)⁻¹), ht c, ← cyc_conj_eq_map, ht c']
    congr 1
    group
  · obtain ⟨e0, he0, overlapIso_one_tmul, hσe⟩ := hA 0
    have hee := padicInt_hom_ext_one p e0 (e 0) he0 (he 0) (overlapIso_one_tmul.trans (he1 0).symm)
    have hse := grp_loc_ext p (ρ σ) (hyp.1.2.2.2.2.1.comp (Continuous.prodMk_right σ)) (e 0) (he 0)
      (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)) 1 (by rw [he1, hσe, hee]; simp)
    have hy2 : (y c : F) ∈ (Cyc (x 0)).map (MulAut.conj (t c)).toMonoidHom := by
      rw [← cyc_conj_eq_map, ← ht]
      exact grp_self _
    obtain ⟨z, hz, hzy⟩ := hy2
    obtain ⟨u, rfl⟩ := (her 0 z).1 hz
    have hyu : (y c : F) = t c * e 0 (Multiplicative.ofAdd (Multiplicative.toAdd u)) * (t c)⁻¹ := hzy.symm
    have hext := padicInt_hom_ext_one p (V.subtype.comp (ey c))
      ((MulAut.conj (t c)).toMonoidHom.comp ((e 0).comp (padicMulHom p (Multiplicative.toAdd u))))
      (continuous_subtype_val.comp (hey c))
      (((continuous_const.mul continuous_id).mul continuous_const).comp
        ((he 0).comp (padicMulHom_cont p _)))
      (by
        show ((ey c (Multiplicative.ofAdd 1) : V) : F) =
          t c * e 0 (Multiplicative.ofAdd (Multiplicative.toAdd u * 1)) * (t c)⁻¹
        rw [hey1, mul_one, hyu])
      (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)))
    have hext' : ((ey c (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) : V) : F) =
        t c * e 0 (Multiplicative.ofAdd (Multiplicative.toAdd u * inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) * (t c)⁻¹ := hext
    refine ⟨⟨ρ σ (t c) * (t c)⁻¹, hV.mem_comm ((hH σ hσ).1 (t c))⟩, inv_mul_cancel_right _ _, ?_⟩
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hext', hyu, map_mul, map_mul, map_inv, hse,
      mul_comm (Multiplicative.toAdd u)]
    group

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CycleJets
