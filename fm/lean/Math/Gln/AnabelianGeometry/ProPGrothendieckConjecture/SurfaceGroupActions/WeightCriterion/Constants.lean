import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantsProjection

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise Matrix

theorem lb_N1 : PlaceValuesAndConjugacy → DecompositionLocalConj → CurveChangeOfConstants → CurveFibreComparison → N1 := by
  intro _ lo cb cu p _ Y Z W K _ _ _ _ _ F D π cv pc ps pe hP hF hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro V hV ⟨k, hk, C⟩
    let c := constantsRingEquiv W.X K
    let c' : algebraicClosure K W.X.Ω ≃ₐ[ℚ_[p]] Qb p := { c.symm with
      commutes' := fun r => W.X.c.injective ((constantsRingEquiv_symm W.X K _).trans (IsScalarTower.algebraMap_apply ℚ_[p] (Qb p) W.X.Ω r)) }
    have : FiniteDimensional ℚ_[p] (k.restrictScalars ℚ_[p]) := Module.Finite.trans (R := ℚ_[p]) K k
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
    have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
    have : FaithfulSMul k (algebraicClosure K W.X.Ω) := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
    have : Module.IsTorsionFree k (algebraicClosure K W.X.Ω) := FaithfulSMul.to_isTorsionFree _ _
    have : IsAlgClosure k (algebraicClosure K W.X.Ω) := ⟨IsAlgClosure.isAlgClosed K, inferInstance⟩
    let k' := (k.restrictScalars ℚ_[p]).map c'.toAlgHom
    refine cu p Y Z _ (lo p Y Z W V hV).1 k' (equivMap _ _).toLinearEquiv.finiteDimensional
      (cb p Y.Q k _ k' (Qb p) ((c.symm.toRingHom.comp (algebraMap k _)).codRestrict k' fun a => ⟨a, a.2, rfl⟩) c.symm _ _ (fun _ => rfl) ?_ C)
    rintro σ σ' d h ⟨e, he, h1, h2⟩
    refine ⟨e, fun y => pe e y ▸ (mem_de_iff_forall_mem_iff W).1 he y, fun y => ?_, conj_iff_eq_action.2 h2⟩
    rw [← constantsRingEquiv_symm W.X K (σ y), h y, h1, pr_eq_res_pi W, c_res_eq_apply_c, constantsRingEquiv_symm, pe]
  · intro d f hf tf ε hε
    rw [← hF] at hf
    obtain ⟨V, hV, o, c, h1, h2⟩ := d f hf (fun h => tf (isAlgebraic_Qb_iff_mem_Cs.2 ((isAlgebraic_iff_mem_constants W.X K).1 h))) ε hε
    have hV := (hP V).2 hV
    have v := ((W.plc V).1.1 hV).1
    rw [← constantsRingEquiv_symm W.X K c] at h2
    exact ⟨V, hV, o, mem_of_valuation_sub_c_lt_one v h2, by rwa [ev_eq_of_valuation_sub_c_lt_one v h2, ← hn c _ (constantsRingEquiv_symm W.X K c).symm]⟩
  · refine forall₂_congr fun x _ => ?_
    have k : ∀ e (H : Subgroup Y.Q), e * Z.j x * e⁻¹ ∈ H.map Z.j ↔ Z.κ e x ∈ H := fun e H => by
      rw [← (Z.inn e x).1, Subgroup.mem_map_iff_mem Z.con.2.1]
    simp only [k, Ac.HoldsNearOne, Cyc, Subgroup.mem_top, true_imp_iff, not_exists, not_forall, exists_prop]
  · refine forall_congr' fun e => ?_
    simp only [conj_iff_eq_action, forall_eq, Ac.H2, h2_action_iff_forall_om_comp_eq_mul, cyclotomicCharacter_eq_padicCyclotomicChar_res W.X (W.π e) (π e).toRingEquiv (pe e), pr_eq_res_pi W]
end ProPGrothendieck.SurfaceActionWeightCriterion
