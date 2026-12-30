import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.FoxMatrixSurjective
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.MarkedGroups
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.CuspConjugators

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Du
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
open scoped MvPowerSeries.WithPiTopology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def groupLikeUnitHomAtEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (hab : ∀ i, IsHom p M.V fun y => M.ab y i) :
    M.V →* (padicIntMvPowerSeries p M.h)ˣ where
  toFun v := groupElementUnit (M.ab (v : X.F))
  map_one' := by
    ext1
    show th p (M.ab 1) = 1
    rw [abelianCoords_one hab, (BinomialCharacter.binomialCharacterProperties_holds p M.h).2.1]
  map_mul' v w := by
    ext1
    show th p (M.ab ((v : X.F) * w)) = th p (M.ab v) * th p (M.ab w)
    rw [abelianCoords_mul hab v.2 w.2, binomialMonomial_add (p := p)]

theorem exists_foxMatrix_generators_splitting_atEveryPrime (hL : ProPSurfaceGroupDuality.LinkStatement p) (hF : ProPSurfaceGroupDuality.FormStatement) (hC : ProPSurfaceGroupDuality.CoefficientProperties p) {X : CtxAtEveryPrime p}
    (M : ModAtEveryPrime X) {g n : ℕ} (α β : Fin g → M.V) (y : Fin n → M.V) (hM : MarkSys p α β y) :
    ∃ ψ : M.V →* (padicIntMvPowerSeries p M.h)ˣ, (∀ v, (ψ v : padicIntMvPowerSeries p M.h) = th p (M.ab (v : X.F))) ∧
      ProPSurfaceGroupDuality.surfaceRelator₄ (ψ ∘ Sum.elim α (Sum.elim β y)) = 1 ∧
      (∀ r, ∑ t, M.D ((Sum.elim α (Sum.elim β y) t : M.V) : X.F) r *
        ProPSurfaceGroupDuality.rho (ψ ∘ Sum.elim α (Sum.elim β y)) t = 0) ∧
      (∀ φ' : M.V → padicIntMvPowerSeries p M.h, ProPSurfaceGroupDuality.IsCoc ψ φ' → ∀ v : M.V, φ' v = ∑ r, M.D (v : X.F) r * φ' (M.b r)) ∧
      ∃ (N : Fin M.R → ProPSurfaceGroupDuality.Gen g n → padicIntMvPowerSeries p M.h) (e : ProPSurfaceGroupDuality.Gen g n → padicIntMvPowerSeries p M.h)
        (Φ : ProPSurfaceGroupDuality.Gen g n → Fin M.R → padicIntMvPowerSeries p M.h),
        (∀ r' r, ∑ t, N r' t * M.D ((Sum.elim α (Sum.elim β y) t : M.V) : X.F) r = if r' = r then 1 else 0) ∧
        ∀ t t', (if t = t' then (1 : padicIntMvPowerSeries p M.h) else 0) =
          ProPSurfaceGroupDuality.rho (ψ ∘ Sum.elim α (Sum.elim β y)) t * e t' +
            ∑ r, Φ t r * M.D ((Sum.elim α (Sum.elim β y) t' : M.V) : X.F) r := by
  obtain ⟨hVo, hb, act, c, up, U, hP, hD, -⟩ := M.ex
  have hab : ∀ i, IsHom p M.V fun y => M.ab y i := hP.2.2.1
  set s' : ProPSurfaceGroupDuality.Gen g n → M.V := Sum.elim α (Sum.elim β y) with hs'
  set ψ := groupLikeUnitHomAtEveryPrime M hab with hψ
  have hψv : ∀ v, (ψ v : padicIntMvPowerSeries p M.h) = th p (M.ab (v : X.F)) := fun v => rfl
  haveI : CompactSpace M.V :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ hVo).isCompact
  have hPV : ProP p M.V := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p X.hyp.1.2.2.1 hVo
  have hPolynomialPresentation : ProPSurfaceGroupDuality.Pres p s' := by
    refine ⟨hM.2.2.1, fun P _ _ hPg σ hσ => ?_⟩
    obtain ⟨t, ht, hu⟩ := hM.2.2.2 P hPg (fun i => σ (ProPSurfaceGroupDuality.ga i)) (fun i => σ (ProPSurfaceGroupDuality.gb i))
      (fun c => σ (ProPSurfaceGroupDuality.gx c)) hσ
    refine ⟨t, ⟨ht.1, ?_⟩, fun t' ht' => hu t' ⟨ht'.1, fun i => ht'.2 (ProPSurfaceGroupDuality.ga i),
      fun i => ht'.2 (ProPSurfaceGroupDuality.gb i), fun c => ht'.2 (ProPSurfaceGroupDuality.gx c)⟩⟩
    rintro (i | i | c)
    · exact ht.2.1 i
    · exact ht.2.2.1 i
    · exact ht.2.2.2 c
  have hCoef : ProPSurfaceGroupDuality.IsCoef p (padicIntMvPowerSeries p M.h) := (hC.2 M.h).1
  have hψc : Continuous fun v : M.V => (ψ v : padicIntMvPowerSeries p M.h) := continuous_of_isLocallyConstant_mk_pow fun k => isLocallyConstant_mk_binomialMonomial hab k
  obtain ⟨hL1, hL2⟩ := hL M.V g n s' hPV hPolynomialPresentation (padicIntMvPowerSeries p M.h) hCoef ψ hψc
  have hrel : ProPSurfaceGroupDuality.surfaceRelator₄ (ψ ∘ s') = 1 := by rw [map_relG, hPolynomialPresentation.1, map_one]
  obtain ⟨hfox, -, hunit, -⟩ := hF (padicIntMvPowerSeries p M.h) g n (ψ ∘ s') hrel
  let cφ : (Fin M.R → padicIntMvPowerSeries p M.h) → M.V → padicIntMvPowerSeries p M.h := fun φ v => ∑ r, M.D (v : X.F) r * φ r
  have hcb : ∀ φ r, cφ φ (M.b r) = φ r := by
    intro φ r
    show ∑ r', M.D ((M.b r : M.V) : X.F) r' * φ r' = φ r
    rw [hD.2.1 r]
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  have hcoc : ∀ φ, ProPSurfaceGroupDuality.IsCoc ψ (cφ φ) := by
    intro φ
    refine ⟨continuous_of_isLocallyConstant_mk_pow fun k => ?_, fun v w => ?_⟩
    · have hl : IsLocallyConstant fun v : M.V => fun r =>
          Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (M.D (v : X.F) r) := isLocallyConstant_pi_fin fun r => hD.2.2.2.1 k r
      have := hl.comp (fun x => ∑ r, x r * Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (φ r))
      convert this using 1
      funext v
      simp only [cφ, Function.comp_apply, map_sum, map_mul]
    · show ∑ r, M.D ((v : X.F) * w) r * φ r = ∑ r, M.D (v : X.F) r * φ r + ψ v * ∑ r, M.D (w : X.F) r * φ r
      rw [hD.1 v v.2 w w.2, hψv]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
        mul_assoc]
  have h1 : ∀ r, ∑ t, M.D ((s' t : M.V) : X.F) r * ProPSurfaceGroupDuality.rho (ψ ∘ s') t = 0 := by
    intro r
    have := hL1 (cφ (Pi.single r 1)) (hcoc _)
    rw [hfox] at this
    have e : ∀ v, cφ (Pi.single r 1) v = M.D (v : X.F) r := fun v => by
      simp [cφ, Pi.single_apply]
    simpa only [dotProduct, Function.comp_apply, e] using this
  have h2 : ∀ a : ProPSurfaceGroupDuality.Gen g n → padicIntMvPowerSeries p M.h, ∑ t, a t * ProPSurfaceGroupDuality.rho (ψ ∘ s') t = 0 →
      ∃ φ : Fin M.R → padicIntMvPowerSeries p M.h, ∀ t, a t = ∑ r, M.D ((s' t : M.V) : X.F) r * φ r := by
    intro a ha
    obtain ⟨φ', ⟨hφ', hφs⟩, -⟩ := hL2 a (by rw [hfox]; exact ha)
    refine ⟨fun r => φ' (M.b r), fun t => ?_⟩
    have key : ∀ v, cφ (fun r => φ' (M.b r)) v = φ' v := fun v =>
      crossedMap_ext_of_basis hb (a := fun v : M.V => M.ab (v : X.F)) (fun v w => abelianCoords_mul hab v.2 w.2)
        (fun k => isLocallyConstant_pi_fin fun j => (isLocallyConstant_toZModPow₃ k).comp_continuous (hab j).1.domRestrict)
        (hcoc _).2 hφ'.2 (fun k => isLocallyConstant_mk_maximalIdeal_pow (hcoc _).1 k) (fun k => isLocallyConstant_mk_maximalIdeal_pow hφ'.1 k)
        (fun r => hcb _ r) v
    rw [← congrFun hφs t]
    exact (key (s' t)).symm
  have h3 : ∀ φ : Fin M.R → padicIntMvPowerSeries p M.h, (∀ t, ∑ r, M.D ((s' t : M.V) : X.F) r * φ r = 0) → φ = 0 := by
    intro φ hφ
    have h0 : ProPSurfaceGroupDuality.IsCoc ψ (fun _ => (0 : padicIntMvPowerSeries p M.h)) := ⟨continuous_const, fun v w => by simp⟩
    obtain ⟨φ0, -, hu⟩ := hL2 0 (by rw [hfox]; simp)
    have e1 := hu (cφ φ) ⟨hcoc φ, funext fun t => hφ t⟩
    have e2 := hu (fun _ => 0) ⟨h0, rfl⟩
    funext r
    have := congrFun (e1.trans e2.symm) (M.b r)
    rw [hcb] at this
    exact this
  obtain ⟨N, e, Φ, hN, hΦ⟩ := split_exact_identities_of_unimodular_ker (fun t r => M.D ((s' t : M.V) : X.F) r) (ProPSurfaceGroupDuality.rho (ψ ∘ s'))
    (ProPSurfaceGroupDuality.gx ⟨0, hM.1⟩) (hunit _) h1 h2 h3
  refine ⟨ψ, hψv, hrel, h1, fun φ' hφ' v => ?_, N, e, Φ, hN, hΦ⟩
  exact (crossedMap_ext_of_basis hb (a := fun v : M.V => M.ab (v : X.F)) (fun v w => abelianCoords_mul hab v.2 w.2)
    (fun k => isLocallyConstant_pi_fin fun j => (isLocallyConstant_toZModPow₃ k).comp_continuous (hab j).1.domRestrict)
    (hcoc _).2 hφ'.2 (fun k => isLocallyConstant_mk_maximalIdeal_pow (hcoc _).1 k) (fun k => isLocallyConstant_mk_maximalIdeal_pow hφ'.1 k)
    (fun r => hcb _ r) v).symm

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Du

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Du
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem inertia_action_cusp_generators_conj_atEveryPrime (X : CtxAtEveryPrime p) (V : Subgroup X.F) (hVo : IsOpen (V : Set X.F)) {n : ℕ} (y : Fin n → V)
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

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Du

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Du
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  MvPowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime]

abbrev basisBoundaryValueAtEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (r : Fin M.R) : padicIntMvPowerSeries p M.h := th p (M.ab (M.b r : X.F)) - 1

theorem sum_foxDerivative_mul_basisBoundaryValue_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (v : M.V) :
    ∑ r, M.D (v : X.F) r * basisBoundaryValueAtEveryPrime M r = th p (M.ab (v : X.F)) - 1 := by
  obtain ⟨-, hb, act, c, up, U, hP, hD, -⟩ := M.ex
  have hab : ∀ i, IsHom p M.V fun y => M.ab y i := hP.2.2.1
  refine crossedMap_ext_of_basis hb (a := fun v : M.V => M.ab (v : X.F)) (fun v w => abelianCoords_mul hab v.2 w.2)
    (fun k => isLocallyConstant_pi_fin fun j => (isLocallyConstant_toZModPow₃ k).comp_continuous (hab j).1.domRestrict)
    (E1 := fun v : M.V => ∑ r, M.D (v : X.F) r * basisBoundaryValueAtEveryPrime M r)
    (E2 := fun v : M.V => th p (M.ab (v : X.F)) - 1) (fun v w => ?_) (fun v w => ?_) (fun k => ?_)
    (fun k => ?_) (fun r => ?_) v
  · show ∑ r, M.D ((v : X.F) * w) r * basisBoundaryValueAtEveryPrime M r = ∑ r, M.D (v : X.F) r * basisBoundaryValueAtEveryPrime M r +
      th p (M.ab (v : X.F)) * ∑ r, M.D (w : X.F) r * basisBoundaryValueAtEveryPrime M r
    rw [hD.1 v v.2 w w.2]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
      mul_assoc]
  · show th p (M.ab ((v : X.F) * w)) - 1 = th p (M.ab (v : X.F)) - 1 +
      th p (M.ab (v : X.F)) * (th p (M.ab (w : X.F)) - 1)
    rw [abelianCoords_mul hab v.2 w.2, binomialMonomial_add (p := p)]
    ring
  · have hl : IsLocallyConstant fun v : M.V => fun r =>
        Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (M.D (v : X.F) r) := isLocallyConstant_pi_fin fun r => hD.2.2.2.1 k r
    have := hl.comp (fun x => ∑ r, x r * Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (basisBoundaryValueAtEveryPrime M r))
    convert this using 1
    funext v
    simp only [Function.comp_apply, map_sum, map_mul]
  · have := (isLocallyConstant_mk_binomialMonomial hab k).comp (fun x => x - 1)
    convert this using 1
    funext v
    simp only [Function.comp_apply, map_sub, map_one]
  · show ∑ r', M.D ((M.b r : M.V) : X.F) r' * basisBoundaryValueAtEveryPrime M r' = th p (M.ab (M.b r : X.F)) - 1
    rw [hD.2.1 r]
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl

theorem foxDerivative_boundary_equivariant_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {act : OpenInertiaAction p M.h} {U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)}
    (hP : Pair p X.ρ M.V act M.ab)
    (hD : IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U) (σ : padicInertiaSubgroup p) (hσ : σ ∈ act.G)
    (r : Fin M.R) : ∑ l, U σ l r * basisBoundaryValueAtEveryPrime M l = openActionSubst p act σ (basisBoundaryValueAtEveryPrime M r) := by
  let σ' : X.H0 := ⟨σ, hP.1 hσ⟩
  have hv : X.ρ σ' (M.b r : X.F) ∈ M.V := ((hP.2.1 σ' hσ _).2 (M.b r).2)
  have e1 := sum_foxDerivative_mul_basisBoundaryValue_atEveryPrime M ⟨_, hv⟩
  have e2 : M.D (X.ρ σ' (M.b r : X.F)) = fun l => U σ l r := by
    rw [hD.2.2.2.2 σ' hσ _ (M.b r).2, hD.2.1 r]
    funext l
    simp only [auxiliaryActionDatum, Matrix.mulVec, dotProduct, Pi.single_apply, apply_ite (openActionSubst p act _), openActionSubst_map_one,
      openActionSubst_map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  simp only at e1
  rw [e2] at e1
  rw [e1, basisBoundaryValueAtEveryPrime, binomialMonomial_action_eq_openActionSubst hP σ' hσ (M.b r).2, openActionSubst_eq_galoisSubstRingHom, map_sub, map_one]

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Du

end
