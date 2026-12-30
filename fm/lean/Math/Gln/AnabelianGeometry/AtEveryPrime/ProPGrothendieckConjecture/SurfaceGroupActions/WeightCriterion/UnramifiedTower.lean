import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.UnramifiedTower
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup


noncomputable section

namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise

theorem tw_of_curveGroupComparison_atEveryPrime : PlaceValuesAndConjugacyAtEveryPrime → CurveGroupComparisonAtEveryPrime → SmoothFibreTowerAtEveryPrime := fun _ _ p _ Y S hk => by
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
