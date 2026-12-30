import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.FoxCalculus.CuspColumns
namespace AbsoluteGrothendieck.MagnusFoxCusps.FoxCalculus
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo
  AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps MvPowerSeries Matrix Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V]
  {ρ : H0 →* MulAut V} {g m : ℕ} {α β : Fin g → V} {x : Fin (m + 1) → V}
  (hg : IsFreeProPBasis p (⊤ : Subgroup V) (g * 2 + m) (bs α β x)) (hK : actionPreservesSubgroup p ρ H0 (⊤ : Subgroup V))

theorem fQ_coeff_zero (c : Fin (g * 2) → ℤ_[p]) : coeff 0 (fQ p g m c) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, fQ, map_prod]
  exact Finset.prod_eq_one fun j _ => constantCoeff_padicBinomialPow_eq_one _ _

theorem galoisSubst_smul (a : padicInertiaSubgroup p → Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) ℤ_[p]) (σ : padicInertiaSubgroup p)
    (t : ℤ_[p]) (f : padicIntMvPowerSeries p (g * 2 + m)) : galoisSubst p a σ (t • f) = t • galoisSubst p a σ f := by
  rw [galoisSubst_ringHom]
  exact map_smul _ t f

theorem galoisSubst_fQ_abelianizationMatrix (σ : padicInertiaSubgroup p) (c : Fin (g * 2) → ℤ_[p]) :
    galoisSubst p (fa p hg hK) σ (fQ p g m c) =
      fQ p g m (fun j => ∑ i, c i * abelianizationMatrix hg hK σ (ab m i) (ab m j)) := by
  rw [fQ, ← galoisSubstRingHom_apply, map_prod]
  simp only [galoisSubstRingHom_apply, galoisSubst_binomialPower, Fin.prod_univ_add]
  simp only [fa, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, mul_zero, binomialPower_zero,
    Finset.prod_const_one, mul_one]
  rw [Finset.prod_comm, fQ]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [binomialPower_sum]

theorem foxMatrix_mul_eq_mul_map_galoisSubst (hAct : isJointlyContinuousAction p H0 V ρ) (hMk : Marked p ρ x) {σ τ : padicInertiaSubgroup p} (hσ : σ ∈ H0)
    (hτ : τ ∈ H0) : fU p hg hK (σ * τ) = fU p hg hK σ * (fU p hg hK τ).map (galoisSubst p (fa p hg hK) σ) := by
  ext i j
  simp only [fU, Matrix.map_apply, Matrix.mul_apply]
  rw [foxMatrix_mul hg hK hAct le_rfl hσ hτ, Matrix.mul_apply]
  simp only [← cuspVariablesZeroHom_apply, map_sum, map_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [cuspVariablesZeroHom_apply, Matrix.map_apply]
  rw [k0_sub p _ _ _ (faE p hg hK hMk ⟨σ, hσ⟩)]

theorem abelianizationMatrix_cusp_handle_eq_zero (hMk : Marked p ρ x) {σ : padicInertiaSubgroup p} (hσ : σ ∈ H0) (c : Fin m) (j : Fin (g * 2)) :
    abelianizationMatrix hg hK σ (cu g c) (ab m j) = 0 := by
  have := abelianizationMatrix_cusp_row p hg hK hMk ⟨σ, hσ⟩ c (ab m j)
  rw [if_neg (handle_index_ne_cusp_index j c), mul_zero] at this
  exact this

theorem cuspCocycle_mul (hAct : isJointlyContinuousAction p H0 V ρ) (hMk : Marked p ρ x) {σ τ : padicInertiaSubgroup p} (hσ : σ ∈ H0)
    (hτ : τ ∈ H0) (c : Fin m) (j : Fin (g * 2)) :
    cuspCocycle p hg hK (σ * τ) c j =
      ∑ i, cuspCocycle p hg hK τ c i * abelianizationMatrix hg hK σ (ab m i) (ab m j) + cuspCocycle p hg hK σ c j := by
  have e1 := foxMatrix_cusp_column p hg hK hMk ⟨σ * τ, H0.mul_mem hσ hτ⟩ c (cu g c)
  have e2 := congrFun (congrFun (foxMatrix_mul_eq_mul_map_galoisSubst p hg hK hAct hMk hσ hτ) (cu g c)) (cu g c)
  rw [Matrix.mul_apply, Finset.sum_eq_single (cu g c)] at e2
  · rw [Matrix.map_apply, foxMatrix_cusp_column p hg hK hMk ⟨σ, hσ⟩ c, foxMatrix_cusp_column p hg hK hMk ⟨τ, hτ⟩ c, if_pos rfl,
      if_pos rfl, galoisSubst_smul, galoisSubst_fQ_abelianizationMatrix] at e2
    rw [if_pos rfl] at e1
    have e3 := congrArg (coeff (Finsupp.single (ab m j) 1)) (e1.symm.trans e2)
    rw [coeff_smul, fQ_coeff_single_one, coeff_single_one_mul₂, coeff_smul, coeff_smul, coeff_smul, coeff_smul,
      fQ_coeff_single_one, fQ_coeff_single_one, fQ_coeff_zero, fQ_coeff_zero] at e3
    have hχ : inertiaCyclotomicCharVal p (σ * τ) = inertiaCyclotomicCharVal p σ * inertiaCyclotomicCharVal p τ := AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.inertiaCyclotomicCharVal_mul σ τ
    have hne : inertiaCyclotomicCharVal p (σ * τ) ≠ 0 := Units.ne_zero _
    refine mul_left_cancel₀ hne ?_
    rw [e3, hχ]
    ring
  · intro l _ hl
    rw [Matrix.map_apply, foxMatrix_cusp_column p hg hK hMk ⟨τ, hτ⟩ c, if_neg hl]
    rw [show galoisSubst p (fa p hg hK) σ 0 = 0 by rw [galoisSubst_ringHom]; exact map_zero _, mul_zero]
  · simp

variable (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (hAct : isJointlyContinuousAction p H0 V ρ)
include hH0 hAct

theorem eventually_dvd_abelianizationMatrix_sub_one (k : ℕ) : ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H0 →
    ∀ i j, (p : ℤ_[p]) ^ k ∣ abelianizationMatrix hg hK σ i j - (1 : Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) ℤ_[p]) i j := by
  have hV : IsOpen ((⊤ : Subgroup V) : Set V) := by
    rw [Subgroup.coe_top]; exact isOpen_univ
  filter_upwards [eventually_fixes_truncatedFoxDerivative hg hK hAct hH0 hV k] with σ hσn hσH i j
  rw [← toZModPow_eq_iff_pow_dvd_sub₂, abelianizationMatrix_apply' hg hK σ hσH hσH, padicAbelianization_spec,
    (hσn hσH hσH i).1, abelianizationModPow_gen, Matrix.one_apply]
  rcases eq_or_ne i j with rfl | h
  · simp
  · simp [h, Ne.symm h]

theorem eventually_foxMatrix_sub_one_mem_pow (k : ℕ) : ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H0 →
    ∀ i j, fU p hg hK σ i j - (1 : Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) (padicIntMvPowerSeries p (g * 2 + m))) i j ∈
      padicSeriesMaximalIdeal p (g * 2 + m) ^ k := by
  have hV : IsOpen ((⊤ : Subgroup V) : Set V) := by
    rw [Subgroup.coe_top]; exact isOpen_univ
  filter_upwards [eventually_fixes_truncatedFoxDerivative hg hK hAct hH0 hV k] with σ hσn hσH i j
  have h1 : foxMatrix hg hK σ i j - (1 : Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) (padicIntMvPowerSeries p (g * 2 + m))) i j ∈
      padicSeriesMaximalIdeal p (g * 2 + m) ^ k := by
    rw [foxMatrix_apply' hg hK σ hσH hσH, ← Ideal.Quotient.eq, padicFoxDerivative_spec,
      (hσn hσH hσH j).2, truncatedFoxDerivative_gen, Matrix.one_apply]
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [h]
  have h2 : k0 p g m ((1 : Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) (padicIntMvPowerSeries p (g * 2 + m))) i j) =
      (1 : Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) (padicIntMvPowerSeries p (g * 2 + m))) i j := by
    rw [Matrix.one_apply]
    split_ifs
    · exact k0_one p
    · exact k0_zero p
  have h3 := k0_mem p k h1
  rwa [← cuspVariablesZeroHom_apply, map_sub, cuspVariablesZeroHom_apply, cuspVariablesZeroHom_apply, h2] at h3

theorem eventually_dvd_cuspCocycle (k : ℕ) : ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H0 →
    ∀ c j, (p : ℤ_[p]) ^ k ∣ cuspCocycle p hg hK σ c j := by
  filter_upwards [eventually_foxMatrix_sub_one_mem_pow p hg hK hH0 hAct (k + 1)] with σ h hσ c j
  have h1 := (mem_maximalIdeal_pow_iff_dvd_coeff₂ p (k + 1) _).1 (h hσ (cu g c) (cu g c)) (Finsupp.single (ab m j) 1)
  rw [Matrix.one_apply_eq, map_sub, coeff_one, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), sub_zero,
    Finsupp.degree_single, Nat.add_sub_cancel] at h1
  exact h1.mul_left _

omit hH0 in
theorem substMatrix_mul_rev (hMk : Marked p ρ x) {σ τ : padicInertiaSubgroup p} (hσ : σ ∈ H0) (hτ : τ ∈ H0) :
    fa p hg hK (σ * τ) = fa p hg hK τ * fa p hg hK σ := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      simp only [fa, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, zero_mul,
        Finset.sum_const_zero, add_zero]
      rw [abelianizationMatrix_mul hg hK hAct le_rfl hσ hτ, Matrix.mul_apply, Fin.sum_univ_add]
      simp only [abelianizationMatrix_cusp_handle_eq_zero p hg hK hMk hσ, mul_zero, Finset.sum_const_zero, add_zero]
    | right c =>
      simp [fa]
  | right c =>
    induction j using Fin.addCases with
    | left j =>
      simp only [fa, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]
      rw [cuspCocycle_mul p hg hK hAct hMk hσ hτ c j]
      simp [Finset.sum_neg_distrib]
      ring
    | right c' =>
      simp [fa]

theorem fmod (hMk : Marked p ρ x) : isSemilinearModuleData p H0 (fa p hg hK) (fU p hg hK) := by
  refine ⟨hH0, fun σ hσ τ hτ => substMatrix_mul_rev p hg hK hAct hMk hσ hτ, fun k => ?_,
    fun σ hσ τ hτ => foxMatrix_mul_eq_mul_map_galoisSubst p hg hK hAct hMk hσ hτ, fun k => ?_⟩
  · filter_upwards [eventually_dvd_abelianizationMatrix_sub_one p hg hK hH0 hAct k, eventually_dvd_cuspCocycle p hg hK hH0 hAct k] with σ h1 h2 hσ i j
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [fa, Matrix.of_apply, Fin.addCases_left]
        exact h1 hσ _ _
      | right c =>
        simp only [fa, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]
        rw [Matrix.one_apply_ne (handle_index_ne_cusp_index i c), sub_zero]
        exact dvd_zero _
    | right c =>
      induction j using Fin.addCases with
      | left j =>
        simp only [fa, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]
        rw [Matrix.one_apply_ne (Ne.symm (handle_index_ne_cusp_index j c)), sub_zero]
        exact (dvd_neg).2 (h2 hσ c j)
      | right c' =>
        simp only [fa, Matrix.of_apply, Fin.addCases_right, Matrix.one_apply, Fin.natAdd_inj]
        split_ifs <;> simp
  · filter_upwards [eventually_foxMatrix_sub_one_mem_pow p hg hK hH0 hAct k] with σ h hσ i j
    exact h hσ i j

end
end AbsoluteGrothendieck.MagnusFoxCusps.FoxCalculus
