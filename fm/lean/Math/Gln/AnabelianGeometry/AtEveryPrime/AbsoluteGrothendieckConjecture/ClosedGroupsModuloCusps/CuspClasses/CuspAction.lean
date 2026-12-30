import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.CuspAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.MarkedGroups
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.CuspConjugators

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eucl_over_atEveryPrime (X : CtxAtEveryPrime p) (V : Subgroup X.F) (hVo : IsOpen (V : Set X.F)) {n : ℕ} (y : Fin n → V)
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
  obtain ⟨H, hHo, -, hH⟩ := cuspConjugatorsInNormalSubgroup_of_markSys_atEveryPrime p X.ρ (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_main p) X.hyp.1.1 X.hyp.1.2.1 hP X.hyp.2.1
    X.hyp.1.2.2.2.2.1 X.hyp.2.2 e he he1 N.toSubgroup N.isNormal' N.isOpen'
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

abbrev eucl_φ_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (r : Fin M.R) : padicIntMvPowerSeries p M.h := th p (M.ab (M.b r : X.F)) - 1

theorem eucl_fund_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (v : M.V) :
    ∑ r, M.D (v : X.F) r * eucl_φ_atEveryPrime M r = th p (M.ab (v : X.F)) - 1 := by
  obtain ⟨-, hb, act, c, up, U, hP, hD, -⟩ := M.ex
  have hab : ∀ i, IsHom p M.V fun y => M.ab y i := hP.2.2.1
  refine crossedMap_ext_of_basis hb (a := fun v : M.V => M.ab (v : X.F)) (fun v w => abelianCoords_mul hab v.2 w.2)
    (fun k => isLocallyConstant_pi_fin fun j => (isLocallyConstant_toZModPow₃ k).comp_continuous (hab j).1.domRestrict)
    (E1 := fun v : M.V => ∑ r, M.D (v : X.F) r * eucl_φ_atEveryPrime M r)
    (E2 := fun v : M.V => th p (M.ab (v : X.F)) - 1) (fun v w => ?_) (fun v w => ?_) (fun k => ?_)
    (fun k => ?_) (fun r => ?_) v
  · show ∑ r, M.D ((v : X.F) * w) r * eucl_φ_atEveryPrime M r = ∑ r, M.D (v : X.F) r * eucl_φ_atEveryPrime M r +
      th p (M.ab (v : X.F)) * ∑ r, M.D (w : X.F) r * eucl_φ_atEveryPrime M r
    rw [hD.1 v v.2 w w.2]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
      mul_assoc]
  · show th p (M.ab ((v : X.F) * w)) - 1 = th p (M.ab (v : X.F)) - 1 +
      th p (M.ab (v : X.F)) * (th p (M.ab (w : X.F)) - 1)
    rw [abelianCoords_mul hab v.2 w.2, binomialMonomial_add (p := p)]
    ring
  · have hl : IsLocallyConstant fun v : M.V => fun r =>
        Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (M.D (v : X.F) r) := isLocallyConstant_pi_fin fun r => hD.2.2.2.1 k r
    have := hl.comp (fun x => ∑ r, x r * Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (eucl_φ_atEveryPrime M r))
    convert this using 1
    funext v
    simp only [Function.comp_apply, map_sum, map_mul]
  · have := (isLocallyConstant_mk_binomialMonomial hab k).comp (fun x => x - 1)
    convert this using 1
    funext v
    simp only [Function.comp_apply, map_sub, map_one]
  · show ∑ r', M.D ((M.b r : M.V) : X.F) r' * eucl_φ_atEveryPrime M r' = th p (M.ab (M.b r : X.F)) - 1
    rw [hD.2.1 r]
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl

theorem boundary_equivariant_of_isFoxDerivationMatrix_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {act : OpenInertiaAction p M.h} {U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)}
    (hP : Pair p X.ρ M.V act M.ab)
    (hD : IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U) (σ : padicInertiaSubgroup p) (hσ : σ ∈ act.G)
    (r : Fin M.R) : ∑ l, U σ l r * eucl_φ_atEveryPrime M l = openActionSubst p act σ (eucl_φ_atEveryPrime M r) := by
  let σ' : X.H0 := ⟨σ, hP.1 hσ⟩
  have hv : X.ρ σ' (M.b r : X.F) ∈ M.V := ((hP.2.1 σ' hσ _).2 (M.b r).2)
  have e1 := eucl_fund_atEveryPrime M ⟨_, hv⟩
  have e2 : M.D (X.ρ σ' (M.b r : X.F)) = fun l => U σ l r := by
    rw [hD.2.2.2.2 σ' hσ _ (M.b r).2, hD.2.1 r]
    funext l
    simp only [auxiliaryActionDatum, Matrix.mulVec, dotProduct, Pi.single_apply, apply_ite (openActionSubst p act _), openActionSubst_map_one,
      openActionSubst_map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  simp only at e1
  rw [e2] at e1
  rw [e1, eucl_φ_atEveryPrime, binomialMonomial_action_eq_openActionSubst hP σ' hσ (M.b r).2, openActionSubst_eq_galoisSubstRingHom, map_sub, map_one]

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃
