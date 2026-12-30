import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.PlaceConjugacy
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.UnramifiedQuotientTower

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise
section
variable {k Q M Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [T2Space Q]
  [Field M] [Algebra k M] [Field Ω] [Algebra M Ω] [Algebra k Ω] [IsScalarTower k M Ω] [IsGalois M Ω]
omit [TopologicalSpace Q] [T2Space Q] [IsGalois M Ω] in
theorem tw_act (π : (Ω ≃ₐ[M] Ω) →* Q) (hs : Function.Surjective π) : ∃ af : Q →* RingAut (fixedField π.ker),
    ∀ γ z, ((af (π γ) z : fixedField π.ker) : Ω) = γ z := by
  have kp : ∀ (γ : (Ω ≃ₐ[M] Ω)) w, w ∈ fixedField π.ker → γ w ∈ fixedField π.ker := fun γ w hw δ => by
    have := hw ⟨γ⁻¹ * δ * γ, by simpa using π.normal_ker.conj_mem _ δ.2 γ⁻¹⟩
    have h2 := congrArg γ this
    change γ (γ.symm ((δ : (Ω ≃ₐ[M] Ω)) (γ w))) = _ at h2
    rwa [AlgEquiv.apply_symm_apply] at h2
  have ex : ∀ d, ∃ t : RingAut (fixedField π.ker), ∀ γ, π γ = d → ∀ z, ((t z : fixedField π.ker) : Ω) = γ z := fun d => by
    obtain ⟨γ, rfl⟩ := hs d
    obtain ⟨t, ht⟩ := exists_ringAut_restrict_of_range_stable (algebraMap (fixedField π.ker) Ω) γ.toRingEquiv fun w =>
      ⟨fun ⟨z, hz⟩ => ⟨⟨w, by simpa using kp γ⁻¹ (γ w) (by rw [show γ w = z from hz.symm]; exact z.2)⟩, rfl⟩,
        fun ⟨z, hz⟩ => ⟨⟨γ w, kp γ w (hz ▸ z.2)⟩, rfl⟩⟩
    refine ⟨t, fun γ' h z => (ht z).trans ?_⟩
    have := congrArg γ (z.2 ⟨γ⁻¹ * γ', by simp [h]⟩)
    change γ (γ.symm (γ' z)) = _ at this
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  choose f hf using ex
  refine ⟨MonoidHom.mk' f fun d e => ?_, fun γ => hf _ γ rfl⟩
  obtain ⟨γ, rfl⟩ := hs d
  obtain ⟨δ, rfl⟩ := hs e
  refine RingEquiv.ext fun z => Subtype.ext ?_
  rw [hf _ (γ * δ) (map_mul _ _ _)]
  show _ = ((f (π γ) (f (π δ) z) : fixedField π.ker) : Ω)
  rw [hf _ γ rfl, hf _ δ rfl]
  rfl
theorem tw_tw {n : ℕ} (hn : IsFunctionFieldOfGenus k M n) (π : (Ω ≃ₐ[M] Ω) →* Q) (hc : Continuous π) (hs : Function.Surjective π)
    (hI : ∀ (V : Place k M) O δ, CurveSurfaceGroup.Ine V O δ → π δ = 1) : ∃ (T : BranchedGaloisCover k Q) (i : T.KK →ₐ[k] Ω), T.IsFreeOnPlacesWithGenus n ∧
    (fx k T.af ⊤).map i = (IsScalarTower.toAlgHom k M Ω).fieldRange ∧ (∀ γ z, i (T.af (π γ) z) = γ (i z)) ∧ ∀ z, (∀ γ, π γ = 1 → γ z = z) → z ∈ i.range := by
  obtain ⟨af, h⟩ := tw_act π hs
  let a0 : (Ω ≃ₐ[M] Ω) →* RingAut Ω := MulSemiringAction.toRingAut _ _
  let j : M →ₐ[k] Ω := IsScalarTower.toAlgHom k M _
  have hL : ProfiniteSurfaceGroupLocal.Lin k a0 := ⟨fun f c => (f.restrictScalars k).commutes c, fun z => stabilizer_isOpen_of_isIntegral z⟩
  have hF : ProfiniteSurfaceGroupLocal.Fix a0 j := fun z => (InfiniteGalois.mem_range_algebraMap_iff_fixed z).symm
  have hk : IsClosed (π.ker : Set ((Ω ≃ₐ[M] Ω))) := isClosed_singleton.preimage hc
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 hk.isCompact
  have hL' : ProfiniteSurfaceGroupLocal.Lin k (a0.comp π.ker.subtype) := ⟨fun f => hL.1 f, fun z => (hL.2 z).preimage continuous_subtype_val⟩
  let i : fixedField π.ker →ₐ[k] Ω :=
    { toRingHom := algebraMap (fixedField π.ker) Ω, commutes' := fun _ => rfl }
  have hF' : ProfiniteSurfaceGroupLocal.Fix (a0.comp π.ker.subtype) i := fun z => ⟨fun hz => ⟨⟨z, hz⟩, rfl⟩, fun ⟨m, hm⟩ => by
    subst hm
    exact m.2⟩
  let j' : M →ₐ[k] fixedField π.ker := IsScalarTower.toAlgHom k M _
  have e : fx k af ⊤ = j'.fieldRange := by
    refine (congrArg (IntermediateField.adjoin k) (?_ : {z | ∀ d ∈ (⊤ : Subgroup Q), af d z = z} = (j'.fieldRange : Set _))).trans
      (IntermediateField.adjoin_self k _)
    refine Set.ext fun z => ⟨fun hz => ?_, ?_⟩
    · obtain ⟨m, hm⟩ := (hF z).1 fun γ => (h γ z).symm.trans (congrArg Subtype.val (hz _ trivial))
      exact ⟨m, Subtype.ext hm⟩
    · rintro ⟨m, rfl⟩ d -
      obtain ⟨γ, rfl⟩ := hs d
      exact Subtype.ext ((h γ _).trans (γ.commutes m))
  have gn : IsFunctionFieldOfGenus k (fx k af ⊤) n := by
    rw [e]
    exact ((genusBasicProperties_holds k M _ _ hn).1 (RingEquiv.refl k) (AlgEquiv.ofInjectiveField j').toRingEquiv
      (AlgEquiv.ofInjectiveField j').commutes _).2 rfl
  have fr : ∀ (O : Place k (fixedField π.ker)) d, ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O → d = 1 := fun O d hd => by
    obtain ⟨γ, rfl⟩ := hs d
    obtain ⟨o1, -, o3⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k _ _ _ _ i hL' hF'
    obtain ⟨O', hO'⟩ := o1 O
    obtain ⟨V, hV⟩ := (ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k _ _ _ _ j hL hF).2.1 O'
    obtain ⟨f, hf⟩ := (o3 O' ⟨O'.1.comap (a0 γ).toRingHom, fun c => by
      show a0 γ _ ∈ O'.1
      rw [hL.1]
      exact O'.2.1 c, fun ht => O'.2.2 (eq_top_iff.2 fun z _ => by
        have : γ.symm z ∈ O'.1.comap (a0 γ).toRingHom := ht.ge (ValuationSubring.mem_top _)
        change γ (γ.symm z) ∈ O'.1 at this
        rwa [AlgEquiv.apply_symm_apply] at this)⟩).1 (ValuationSubring.ext _ _ fun z => by
      rw [hO', hd z, ← hO']
      show ((af (π γ) z : fixedField π.ker) : Ω) ∈ O'.1 ↔ γ z ∈ O'.1
      rw [h])
    have := hI V O'.1 (γ * f) ⟨hV, hf⟩
    rwa [map_mul, show π f = 1 from f.2, mul_one] at this
  refine ⟨⟨fixedField π.ker, af, ⟨fun d c => ?_, fun z => ?_⟩, (injective_iff_map_eq_one _).2 fun d hd => ?_, ⟨_, gn⟩,
    ∅, fun O d h1 h2 => (h1 (fr O d h2)).elim⟩, i, ⟨gn, fr⟩, (congrArg (·.map i) e).trans (AlgHom.map_fieldRange _ _), h, fun z hz => ⟨⟨z, fun γ => hz γ γ.2⟩, rfl⟩⟩
  · obtain ⟨γ, rfl⟩ := hs d
    exact Subtype.ext ((h γ _).trans (hL.1 γ c))
  · refine (hc.isClosedMap.isQuotientMap hc hs).isOpen_preimage.1 ?_
    convert hL.2 z using 1
    exact Set.ext fun γ => ⟨fun hz => (h γ z).symm.trans (congrArg Subtype.val hz), fun hz => Subtype.ext ((h γ z).trans hz)⟩
  · obtain ⟨γ, rfl⟩ := hs d
    have : γ ∈ (IntermediateField.fixedField π.ker).fixingSubgroup :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => (h γ ⟨z, hz⟩).symm.trans (by rw [hd]; rfl)
    rwa [InfiniteGalois.fixingSubgroup_fixedField ⟨π.ker, hk⟩] at this
end
theorem tw_of_curveGroupComparison : PlaceValuesAndConjugacy → CurveGroupComparison → SmoothFibreTower := fun _ _ p _ Y S hk => by
  classical
  have em : IsEmpty (Fin S.k) := by rw [hk]; infer_instance
  have r0 : S.r = 0 := by
    have := S.conn (fun v _ => if v = 0 then 1 else 0) (fun _ => IsLocallyConstant.const _) (fun _ _ _ _ => rfl) (fun i => em.elim i) 0 (Fin.last _) 1 1
    by_contra n
    simp [n] at this
  have u : ∀ v : Fin (S.r + 1), v = 0 := fun v => Fin.ext (by have := v.2; simp; omega)
  have g : S.gv 0 = Y.g := by
    have := S.cnt
    rw [Finset.sum_eq_single 0 (fun v _ n => (n (u v)).elim) (by simp)] at this
    omega
  have hL := g ▸ (S.curveCondition 0).2
  have := isAlgebraic_of_gn hL
  have := isGalois_of_isAlgebraic_ambient (L := S.M 0)
  let ψ := algEquivMulEquivFixing S.X (S.M 0)
  let π : (S.X.Ω ≃ₐ[S.M 0] S.X.Ω) →* Y.Q := MonoidHom.mk' (fun γ => S.π 0 (ψ γ)) fun a b => S.mul 0 _ (ψ a).2 _ (ψ b).2
  have hc : Continuous π := continuous_of_continuousAt_one π fun U h => by
    rw [map_one] at h
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 h)
    obtain ⟨T, f, l⟩ := S.con 0 N.toOpenSubgroup
    exact Filter.mem_map.2 <| Filter.mem_of_superset ((isOpen_setOf_fixes_of_finite f).mem_nhds fun _ _ => rfl) fun γ m =>
      interior_subset (s := U) (hN (l _ (mem_Fx_iff_forall_apply_eq.2 fun z o => o.elim (m z) (mem_Fx_iff_forall_apply_eq.1 (ψ γ).2 z))))
  have hs : Function.Surjective π := fun q => by
    by_contra n
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := (· * q) ⁻¹' (Set.range π)ᶜ)
      ((isCompact_range hc).isClosed.isOpen_compl.preimage (continuous_mul_const q)) (by simpa using n)
    have o : IsOpen ((N.toSubgroup ⊔ π.range : Subgroup Y.Q) : Set Y.Q) := Subgroup.isOpen_mono le_sup_left N.isOpen
    have := S.conn (fun _ => ((N.toSubgroup ⊔ π.range : Subgroup Y.Q) : Set Y.Q).indicator 1)
      (fun _ => (LocallyConstant.indicator (LocallyConstant.const _ 1) ⟨Subgroup.isClosed_of_isOpen _ o, o⟩).isLocallyConstant)
      (fun v f s m => by
        obtain rfl := u v
        have : S.π 0 s ∈ N.toSubgroup ⊔ π.range := Subgroup.mem_sup_right ⟨ψ.symm ⟨s, m⟩, rfl⟩
        simp [Set.indicator, mul_mem_cancel_right this]) (fun i => em.elim i) 0 0 q 1
    have m : q ∈ N.toSubgroup ⊔ π.range := by
      by_contra m
      simp [m] at this
    obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 m
    exact hN (inv_mem ha) (by simpa using hb)
  obtain ⟨T, i, a, b, c, d⟩ := tw_tw hL π hc hs fun V O δ h => (S.ker 0 (ψ δ)).2 fun N _ _ _ l =>
    l O ((pl_iff_exists_place_comap_eq₂ O).2 ⟨V, h.1⟩) (fun b => em.elim b.1) _ (smul_valuationSubring_eq_iff₂.2 fun z => (h.2 z).symm)
  exact ⟨r0, T, i, a, b.trans (S.M 0).fieldRange_val, fun q => (hs q).elim fun γ e => ⟨_, (ψ γ).2, e⟩, fun s m => c (ψ.symm ⟨s, m⟩),
    fun z h => d z fun γ => h _ (ψ γ).2⟩
end ProPGrothendieck.SurfaceActionWeightCriterion
