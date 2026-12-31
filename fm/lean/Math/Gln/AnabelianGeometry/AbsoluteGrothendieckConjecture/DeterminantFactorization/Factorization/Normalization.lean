import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.Factorization.Units
namespace AbsoluteGrothendieck.DeterminantFactorization.TelescopingFactorization
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  MvPowerSeries Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime]

theorem exists_normalized_cusp_decomposition (hp : p ≠ 2) (hGR : GroupElementLinearTermRules p) (hPU : GroupRingSubstitutionRules p) (hPC : SubstitutionJointContinuity p) (hE : GroupRingEvaluationRules p) (hS : SenWeightRules p)
    (hSu : CocycleSupportDecomposition p) (hI : IntegralWeightSums p) (hT : LinearTermTorsion p) (hLT : LubinTateCharacterWeights p) {h n : ℕ} {H : Subgroup (padicInertiaSubgroup p)}
    {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]} {x : Fin n → Fin h → ℤ_[p]} {ν : padicInertiaSubgroup p → padicIntMvPowerSeries p h}
    {φ : Fin n → ℂ_[p] → ℂ_[p]} (hn : 3 ≤ n) (e0 : Fin n) (hA : Act p H a) (hC : Cusps p H a x)
    (hν : IsAugmentationAddCocycle p H a ν) (hl : ∀ σ ∈ H, lin p (ν σ) = 0) (hφ : ∀ e, φ e 1 = 0) (hW : HasCocycleWeights p ν (cuspWeightSum p x φ))
    (hZ : IsIntegralOnTorsionPoints p (cuspWeightSum p x φ)) :
    ∃ (m : ℕ) (μ : padicIntMvPowerSeries p h) (νc : Fin n → padicInertiaSubgroup p → padicIntMvPowerSeries p 1), 2 ≤ μ.order ∧
      (∀ e, IsAugmentationAddCocycle p H (tw p 1) (νc e) ∧ (HasCocycleWeights p (νc e) fun ξ => ((p ^ m : ℕ) : ℂ_[p]) * φ e (ξ 0)) ∧
        ∀ σ ∈ H, lin p (νc e σ) = lin p (νc e0 σ)) ∧
      ∀ σ ∈ H, (p ^ m) • ν σ = ∑ e, push p ![x e] (νc e σ) + (push p (a σ) μ - μ) := by
  obtain ⟨μ, νc, hμ, hνc, hEq⟩ := hSu hp h n H a x ν φ hn hA hC hν hφ hW
  have hH := hA.1
  have tors : ∀ e, ∃ (m : ℕ) (b : ℤ_[p]), ∀ σ ∈ H,
      (p : ℤ_[p]) ^ m * lin p (νc e σ - νc e0 σ) 0 = (inertiaCyclotomicCharVal p σ - 1) * b := fun e => by
    refine hT hp hLT H _ _ hH (isAugmentationAddCocycle_sub hPU (hνc e).1 (hνc e0).1) (hasCocycleWeights_sub hp hE hS (hνc e).2 (hνc e0).2)
      fun ξ hξ => ?_
    obtain ⟨k, hk⟩ := hξ
    exact (hI h n x φ hn hC.1 hφ hZ (ξ 0) (ξ 0) ⟨k, fun i => by fin_cases i <;> exact hk 0⟩ e e0).2.2
  choose m b hb using tors
  let M : ℕ := ∑ e, m e
  have hM : ∀ e, m e ≤ M := fun e => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
  let t : Fin n → padicIntMvPowerSeries p 1 := fun e => ((p : ℤ_[p]) ^ (M - m e) * b e) • (grp p (fun _ : Fin 1 => 1) - 1)
  have ht0 : ∀ e, constantCoeff (t e) = 0 := fun e => by
    simp only [t, MvPowerSeries.smul_eq_C_mul, map_mul, map_sub, ((hGR 1).2.2.1 _).1, map_one, sub_self, mul_zero]
  have ht1 : ∀ e, lin p (t e) 0 = (p : ℤ_[p]) ^ (M - m e) * b e := fun e => by
    simp only [t, lin_map_smul, lin_map_sub, ((hGR 1).2.2.1 _).2, lin_map_one]
    simp
  let ν' : Fin n → padicInertiaSubgroup p → padicIntMvPowerSeries p 1 := fun e σ => (p ^ M) • νc e σ - (push p (tw p 1 σ) (t e) - t e)
  have hl' : ∀ e, ∀ σ ∈ H, lin p (ν' e σ) = fun _ => (p : ℤ_[p]) ^ M * lin p (νc e0 σ) 0 := fun e σ hσ => by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have h1 := hb e σ hσ
    have h2 : (p : ℤ_[p]) ^ M = (p : ℤ_[p]) ^ (M - m e) * (p : ℤ_[p]) ^ m e := by
      rw [← pow_add, Nat.sub_add_cancel (hM e)]
    rw [lin_map_sub, Pi.sub_apply] at h1
    simp only [ν']
    rw [lin_map_sub, lin_map_sub, lin_push_of_rules hPU, ← Nat.cast_smul_eq_nsmul ℤ_[p], lin_map_smul]
    simp only [Fin.sum_univ_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ht1, tw, Matrix.smul_apply,
      Matrix.one_apply_eq, mul_one, Nat.cast_pow]
    rw [h2]
    linear_combination (p : ℤ_[p]) ^ (M - m e) * h1
  let μ' : padicIntMvPowerSeries p h := (p ^ M) • μ + ∑ e, push p ![x e] (t e)
  have hEq' : ∀ σ ∈ H, (p ^ M) • ν σ = ∑ e, push p ![x e] (ν' e σ) + (push p (a σ) μ' - μ') := fun σ hσ => by
    have h1 : ∀ e, push p ![x e] (push p (tw p 1 σ) (t e)) = push p (a σ) (push p ![x e] (t e)) := fun e =>
      push_push_tw_of_mul_eq_smul hPU (Matrix.of ![x e]) (a σ) σ (by
        ext i k
        fin_cases i
        exact congrFun (hC.2 σ hσ e) k) (t e)
    simp only [ν', μ', push_sub_of_rules hPU, push_add_of_rules hPU, push_sum_of_rules hPU, h1, ← Nat.cast_smul_eq_nsmul ℤ_[p], push_smul_of_rules hPU,
      hEq σ hσ, smul_add, smul_sub, Finset.smul_sum, Finset.sum_sub_distrib]
    abel
  have hfix : ∀ σ ∈ H, lin p μ' ᵥ* a σ = lin p μ' := fun σ hσ => by
    have h1 := congrArg (lin p) (hEq' σ hσ)
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p], lin_map_smul, hl σ hσ, smul_zero, lin_map_add, lin_map_sum, lin_map_sub,
      ((hPU.2 h h (a σ)).2.2.2 μ').2] at h1
    simp only [lin_push_of_rules hPU, hl' _ σ hσ, Fin.sum_univ_one, Matrix.cons_val_zero, ← Finset.smul_sum, hC.1.1,
      smul_zero, zero_add] at h1
    exact sub_eq_zero.1 h1.symm
  refine ⟨M, μ' - grp p (lin p μ') + 1, ν', ?_, fun e => ⟨?_, ?_, fun σ hσ => by rw [hl' e σ hσ, hl' e0 σ hσ]⟩,
    fun σ hσ => ?_⟩
  · refine ((hGR h).2.2.2.2.2 _).2 ⟨?_, ?_⟩
    · simp only [μ', map_add, map_sub, map_one, ((hGR h).2.2.1 _).1, map_nsmul, hμ, map_sum, constantCoeff_push_of_rules hPU, ht0]
      simp
    · rw [lin_map_add, lin_map_sub, ((hGR h).2.2.1 _).2, lin_map_one, sub_self, add_zero]
  · exact isAugmentationAddCocycle_sub hPU (isAugmentationAddCocycle_and_hasCocycleWeights_nsmul hp hPU hE hS (hνc e).1 (hνc e).2 _).1 (coboundary_cocycle_and_hasCocycleWeights_zero hp hPU hPC hE hS hH (t e)).1
  · have := hasCocycleWeights_sub hp hE hS (isAugmentationAddCocycle_and_hasCocycleWeights_nsmul hp hPU hE hS (hνc e).1 (hνc e).2 (p ^ M)).2
      (coboundary_cocycle_and_hasCocycleWeights_zero hp hPU hPC hE hS hH (t e)).2
    simpa only [sub_zero] using this
  · rw [hEq' σ hσ, push_add_of_rules hPU _ _ 1, push_sub_of_rules hPU _ μ', push_apply_one_of_rules hPU, (hPU.2 h h (a σ)).2.1, hfix σ hσ]
    abel
end
end AbsoluteGrothendieck.DeterminantFactorization.TelescopingFactorization
