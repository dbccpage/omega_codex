import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.FoxCalculus.CuspVariablesZero
namespace AbsoluteGrothendieck.MagnusFoxCusps.FoxCalculus
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo
  AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps MvPowerSeries Matrix Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V]
  {ρ : H0 →* MulAut V} {g m : ℕ} {α β : Fin g → V} {x : Fin (m + 1) → V}
  (hg : IsFreeProPBasis p (⊤ : Subgroup V) (g * 2 + m) (bs α β x)) (hK : actionPreservesSubgroup p ρ H0 (⊤ : Subgroup V))

theorem abelianizationMatrix_cusp_row (hMk : Marked p ρ x) (σ : H0) (c : Fin m) (j : Fin (g * 2 + m)) :
    abelianizationMatrix hg hK σ (cu g c) j = inertiaCyclotomicCharVal p σ * (if j = cu g c then 1 else 0) := by
  obtain ⟨e', he', he1, ht⟩ := cusp_padicPow_conj_action p hK hMk c
  obtain ⟨t, htσ⟩ := ht σ
  rw [abelianizationMatrix_apply hg hK σ σ.2, htσ]
  have h1 := congrFun (padicAbelianization_mul hg (t * e' (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)))) t⁻¹) j
  have h2 := congrFun (padicAbelianization_mul hg t (e' (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))))) j
  have h3 := congrFun (padicAbelianization_mul hg t t⁻¹) j
  rw [mul_inv_cancel, padicAbelianization_one] at h3
  simp only [Pi.add_apply, Pi.zero_apply] at h1 h2 h3
  rw [h1, h2, padicAbelianization_cusp_pow p hg e' he' c he1]
  linear_combination -h3

theorem faE (hMk : Marked p ρ x) (σ : H0) :
    abelianizationMatrix hg hK σ * fE p g m = fE p g m * fa p hg hK σ := by
  ext i j
  rw [fE, Matrix.mul_diagonal, Matrix.diagonal_mul]
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j => simp [fa, Fin.append_left]
    | right c => simp [fa, Fin.append_left, Fin.append_right]
  | right c =>
    induction j using Fin.addCases with
    | left j =>
      rw [abelianizationMatrix_cusp_row p hg hK hMk σ c, if_neg (handle_index_ne_cusp_index j c)]
      simp [Fin.append_right]
    | right c' => simp [Fin.append_right]

theorem fox_chain_rule_cusp_vars_zero (hAct : isJointlyContinuousAction p H0 V ρ) (hMk : Marked p ρ x) (σ : H0) (w : (⊤ : Subgroup V))
    (i : Fin (g * 2 + m)) :
    k0 p g m (padicFoxDerivative hg (restrictedAutomorphism hK σ σ.2 w) i) =
      ∑ l, fU p hg hK σ i l * galoisSubst p (fa p hg hK) σ (k0 p g m (padicFoxDerivative hg w l)) := by
  rw [foxDerivative_restrictedAutomorphism hg hK hAct σ σ.2 w i, ← cuspVariablesZeroHom_apply, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, cuspVariablesZeroHom_apply, cuspVariablesZeroHom_apply, k0_sub p _ _ _ (faE p hg hK hMk σ)]
  rfl

theorem exists_foxMatrix_cusp_column (hMk : Marked p ρ x) (σ : H0) (c : Fin m) :
    ∃ κt : Fin (g * 2) → ℤ_[p], ∀ l, fU p hg hK σ l (cu g c) =
      if l = cu g c then inertiaCyclotomicCharVal p σ • fQ p g m κt else 0 := by
  obtain ⟨e', he', he1, ht⟩ := cusp_padicPow_conj_action p hK hMk c
  obtain ⟨t, htσ⟩ := ht σ
  refine ⟨fun j => padicAbelianization hg t (ab m j), fun l => ?_⟩
  have hθ1 : fθk p hg (e' (Multiplicative.ofAdd 1)) = 1 := by rw [he1, foxCharacter_cusp_eq_one]
  have hθe := map_padicPow_eq_one_of_map_eq_one p (fθk p hg) (fθk_lc p hg) e' he' hθ1 (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))
  have e1 : fU p hg hK σ l (cu g c) = foxDerivativeCuspZero p hg (restrictedAutomorphism hK σ σ.2 (bs α β x (cu g c))) l := by
    rw [fU, Matrix.map_apply, foxMatrix_apply hg hK σ σ.2]
    rfl
  rw [e1, htσ, fDk_conj p hg t _ hθe,
    derivation_padicPow_eq_smul p (fun v => foxDerivativeCuspZero p hg v l) (fθk p hg) (fun v w => fDk_crossed p hg v w l)
      (fun k => fDk_lc p hg k l) e' he' hθ1 _, he1, fDk_gen, fθk_eq]
  simp only [Pi.single_apply]
  split_ifs
  · rw [mul_smul_comm, mul_one]
  · rw [smul_zero, mul_zero]

theorem cuspCocycle_eq_of_cusp_column (σ : H0) (c : Fin m) (κt : Fin (g * 2) → ℤ_[p])
    (h : ∀ l, fU p hg hK σ l (cu g c) = if l = cu g c then inertiaCyclotomicCharVal p σ • fQ p g m κt else 0) :
    cuspCocycle p hg hK σ c = κt := by
  funext j
  rw [cuspCocycle, h, if_pos rfl, coeff_smul, fQ_coeff_single_one, ← mul_assoc]
  simp only [inertiaCyclotomicCharVal]
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

theorem foxMatrix_cusp_column (hMk : Marked p ρ x) (σ : H0) (c : Fin m) (l : Fin (g * 2 + m)) :
    fU p hg hK σ l (cu g c) = if l = cu g c then inertiaCyclotomicCharVal p σ • fQ p g m (cuspCocycle p hg hK σ c) else 0 := by
  obtain ⟨κt, h⟩ := exists_foxMatrix_cusp_column p hg hK hMk σ c
  rw [cuspCocycle_eq_of_cusp_column p hg hK σ c κt h]
  exact h l

end
end AbsoluteGrothendieck.MagnusFoxCusps.FoxCalculus
