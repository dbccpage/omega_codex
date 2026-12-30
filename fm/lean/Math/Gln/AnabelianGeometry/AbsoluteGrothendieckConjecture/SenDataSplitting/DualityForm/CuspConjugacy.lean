import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.CuspConjugators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Restriction.Main

namespace AbsoluteGrothendieck.W71.Du
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_open_cusp_eq_conj_chi_pow (X : Ctx p) (V : Subgroup X.F) (hVo : IsOpen (V : Set X.F)) {n : ℕ} (y : Fin n → V)
    (hC : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x V y) :
    ∃ (ey : Fin n → Multiplicative ℤ_[p] →* V) (H : Subgroup (padicInertiaSubgroup p)), (∀ c : Fin n, Continuous (ey c)) ∧
      (∀ c : Fin n, ey c (Multiplicative.ofAdd 1) = y c) ∧ IsOpen (H : Set (padicInertiaSubgroup p)) ∧
      ∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ c : Fin n, ∃ v : V, X.ρ σ (y c : X.F) =
        ((v * ey c (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) * v⁻¹ : V) : X.F) := by
  have hP : ProP p X.F := X.hyp.1.2.2.1
  have : CompactSpace V := isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ hVo).isCompact
  have hPV : ProP p V := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hP hVo
  choose e he he1 her using fun c : Fin X.n => exists_padicInt_hom_range_cyc p hP (X.x c)
  choose ey hey hey1 _ using fun c : Fin n => exists_padicInt_hom_range_cyc p hPV (y c)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hVo V.one_mem
  obtain ⟨H, hHo, -, hH⟩ := loc_main_of p (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_main p) X.H0 X.F X.ρ X.g X.n X.α X.β X.x X.hyp
    e he he1 N.toSubgroup N.isNormal' N.isOpen'
  refine ⟨ey, H, hey, hey1, hHo, fun σ hσ c => ?_⟩
  obtain ⟨h1, h2⟩ := hH σ hσ
  obtain ⟨c', t, ht⟩ := hC.1 c
  obtain ⟨s, hs, hse⟩ := h2 c'
  have hy : (y c : X.F) ∈ Cyc (t * X.x c' * t⁻¹) := by
    have := grp_self (y c : X.F)
    rw [ht] at this
    exact this.1
  have hcm := grp_cyc_map (MulAut.conj t).toMonoidHom
    ((continuous_const.mul continuous_id).mul continuous_const) (X.x c')
  have hy2 : (y c : X.F) ∈ (Cyc (X.x c')).map (MulAut.conj t).toMonoidHom := by
    rw [← hcm]; exact hy
  obtain ⟨z, hz, hzy⟩ := hy2
  obtain ⟨u, rfl⟩ := (her c' z).1 hz
  have hyu : (y c : X.F) = t * e c' (Multiplicative.ofAdd (Multiplicative.toAdd u)) * t⁻¹ := hzy.symm
  have hext := padicInt_hom_ext_one p (V.subtype.comp (ey c))
    ((MulAut.conj t).toMonoidHom.comp ((e c').comp (padicMulHom p (Multiplicative.toAdd u))))
    (continuous_subtype_val.comp (hey c))
    (((continuous_const.mul continuous_id).mul continuous_const).comp
      ((he c').comp (padicMulHom_cont p _)))
    (by
      show ((ey c (Multiplicative.ofAdd 1) : V) : X.F) =
        t * e c' (Multiplicative.ofAdd (Multiplicative.toAdd u * 1)) * t⁻¹
      rw [hey1, mul_one, hyu])
    (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)))
  have hext' : ((ey c (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) : V) : X.F) =
      t * e c' (Multiplicative.ofAdd (Multiplicative.toAdd u * inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) * t⁻¹ := hext
  have hg : t * (t⁻¹ * X.ρ σ t * s) * t⁻¹ ∈ N.toSubgroup :=
    N.isNormal'.conj_mem _ (N.toSubgroup.mul_mem (h1 t) hs) t
  refine ⟨⟨_, hN hg⟩, ?_⟩
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hext', hyu, map_mul, map_mul, map_inv, hse,
    mul_comm (Multiplicative.toAdd u)]
  group

end
end AbsoluteGrothendieck.W71.Du
