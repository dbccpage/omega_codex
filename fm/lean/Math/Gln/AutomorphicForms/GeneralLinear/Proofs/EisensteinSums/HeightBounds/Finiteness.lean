import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.HeightBounds.CompactTorusSet

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeightFiniteness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_cpt → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef3 → ReductionTheory.St_uni → ConverseTheoremPreliminaries.St_cnt → St_fin := by
  intro _ _ _ _ hl hcpt hm ho hu hcnt k _ _ _ m C M y
  have HO := ho k (m + 1)
  have HM := hm (Ad k) (m + 1)
  have Hm := hm k (m + 1)
  obtain ⟨B, hB⟩ := (HO.cpt C).exists_bound_of_continuousOn HO.lnd.1.continuousOn
  obtain ⟨T, cT, hT⟩ := exists_isCompact_torus_of_bounded_roots (hl k) hcpt (m + 1) C (lnd y - B) M
  obtain ⟨-, Bs, -, -, -, -, -, -, -, -, ⟨CB, hCB⟩, hfd, -⟩ := hu k (m + 1) 0
  obtain ⟨K, hK⟩ : ∃ K : Set (G k (m + 1)), K = BoundedEntriesSet₂ CB * (dg '' T) * BoundedEntriesSet₂ C * {y⁻¹} := ⟨_, rfl⟩
  have cK : IsCompact K := hK ▸ (((HO.cpt CB).mul (cT.image GeneralLinearForms.Proofs₂.MatrixMapContinuity.continuous_diagonalGL₃)).mul (HO.cpt C)).mul isCompact_singleton
  obtain ⟨_, _, hs⟩ := hcnt k (m + 1) K cK
  obtain ⟨s, -, hs⟩ := hs (fun _ => 0) 0 le_rfl (by simp)
  have z0 : zr k 0 = 1 := by
    have h := (hl k).zr'.2 0 0
    rw [add_zero] at h
    exact (mul_eq_left (a := zr k 0)).1 h.symm
  have d1 : (dg fun _ : Fin (m + 1) => zr k 0 : G k (m + 1)) = 1 := by
    rw [z0]; apply Units.ext; simp [dg]
  refine Set.Finite.subset (Set.Finite.biUnion s.finite_toSet (t := fun δ => {γ : RationalUnipotentCosets k m | ∃ ν, Uni ν ∧ δ = ν * up m.le_succ γ.out})
    fun δ _ => Set.Subsingleton.finite ?_) ?_
  · rintro γ₁ ⟨ν₁, h₁, e₁⟩ γ₂ ⟨ν₂, h₂, e₂⟩
    have e : up m.le_succ (γ₂.out * γ₁.out⁻¹) = ν₂⁻¹ * ν₁ := by
      rw [map_mul, map_inv, eq_inv_mul_iff_mul_eq, ← mul_assoc, ← e₂, e₁]; group
    have q1 : IsUnipotentFromRow 0 (ν₂⁻¹ * ν₁) := (Hm.qs 0).2.1 _ _ ((Hm.qs 0).2.2 _ ((Hm.z0 ν₂).1.1 h₂)) ((Hm.z0 ν₁).1.1 h₁)
    rw [← e, (Hm.up m m.le_succ _).2.1 0 (Nat.zero_le _)] at q1
    have hU : Uni (γ₂.out * γ₁.out⁻¹) := ((hm k m).z0 _).1.2 q1
    rw [← Quotient.out_eq' γ₁, ← Quotient.out_eq' γ₂]
    exact Quotient.sound' (QuotientGroup.rightRel_apply.2 (Subgroup.subset_closure hU))
  · rintro γ ⟨u, t, o, hu', ho', hr, e⟩
    have ru : (rat (up m.le_succ γ.out) : G k (m + 1)) = up m.le_succ (rat γ.out) := (Hm.map (Ad k) (algebraMap k (Ad k))).2.1 m _ γ.out
    have l1 : lnd (up m.le_succ (rat γ.out) : G k (m + 1)) = 0 := by rw [← ru]; exact HO.lnd.2.2 _
    have l2 := congrArg lnd e
    rw [HO.lnd.2.1, HO.lnd.2.1, HO.lnd.2.1, l1, GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant.logNormDet_eq_zero_of_unipotent₂ (hl k) HM u hu', GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant.logNormDet_diagonal_eq_sum (hl k) HM] at l2
    have l3 := abs_le.1 ((Real.norm_eq_abs _).symm ▸ hB o ho')
    have tT : t ∈ T := hT t hr (by linarith [l3.2])
    obtain ⟨⟨ν, hν⟩, h1, -⟩ := hfd u ((HM.z0 u).2.1.1 hu')
    refine Set.mem_iUnion₂.2 ⟨ν * up m.le_succ γ.out, Finset.mem_coe.2 (hs _ ?_), ν, (Hm.z0 ν).2.1.2 hν, rfl⟩
    rw [d1, inv_one, one_mul, mul_one, map_mul, ru, eq_mul_inv_of_mul_eq e, hK]
    have : rat ν * (u * dg t * o * y⁻¹) = rat ν * u * dg t * o * y⁻¹ := by simp only [mul_assoc]
    rw [this]
    exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul (hCB h1) ⟨t, tT, rfl⟩) ho') rfl

end GeneralLinearForms.Proofs₂.HeightFiniteness
