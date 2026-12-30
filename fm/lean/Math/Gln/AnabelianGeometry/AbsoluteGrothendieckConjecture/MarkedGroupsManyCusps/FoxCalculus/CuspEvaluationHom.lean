import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.FoxCalculus.Defs
namespace AbsoluteGrothendieck.MagnusFoxCusps.FoxCalculus
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo
  AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps MvPowerSeries Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {g m : ℕ}

theorem handle_index_ne_cusp_index (i : Fin (g * 2)) (c : Fin m) : ab m i ≠ cu g c := by
  intro h
  have h1 := congrArg Fin.val h
  simp only [ab, cu, Fin.val_castAdd, Fin.val_natAdd] at h1
  omega

theorem galoisSubstSeries_cuspEvaluation_eq_append (i : Fin (g * 2 + m)) :
    galoisSubstSeries p (fun _ => fE p g m) 1 i =
      Fin.append (fun j : Fin (g * 2) => (X (ab m j) : padicIntMvPowerSeries p (g * 2 + m))) (fun _ : Fin m => 0) i := by
  unfold galoisSubstSeries
  rw [Finset.prod_eq_single i (fun j _ hj => by
    simp only [fE, Matrix.diagonal_apply_ne _ (Ne.symm hj)]; exact binomialPower_zero (p := p) j)
    (fun h => absurd (Finset.mem_univ i) h)]
  simp only [fE, Matrix.diagonal_apply_eq]
  induction i using Fin.addCases with
  | left j =>
    simp only [Fin.append_left]
    have := binomialPower_natCast p (ab m j) 1
    simp only [Nat.cast_one, pow_one] at this
    rw [this]
    ring
  | right c =>
    simp only [Fin.append_right, binomialPower_zero, sub_self]

theorem cuspEvaluation_prod_pow_eq_ite_monomial (d : Fin (g * 2 + m) →₀ ℕ) :
    (d.prod fun s e => (Fin.append (fun j : Fin (g * 2) => (X (ab m j) : padicIntMvPowerSeries p (g * 2 + m)))
      (fun _ : Fin m => 0) s) ^ e) =
      if ∀ c, d (cu g c) = 0 then monomial d 1 else 0 := by
  split_ifs with h
  · rw [monomial_eq', map_one, one_mul]
    refine Finsupp.prod_congr fun s hs => ?_
    induction s using Fin.addCases with
    | left j => rw [Fin.append_left]
    | right c => exact absurd (h c) (Finsupp.mem_support_iff.1 hs)
  · push Not at h
    obtain ⟨c, hc⟩ := h
    refine Finset.prod_eq_zero (i := cu g c) (Finsupp.mem_support_iff.2 hc) ?_
    simp only [cu, Fin.append_right]
    exact zero_pow hc

theorem k0_coeff (f : padicIntMvPowerSeries p (g * 2 + m)) (M : Fin (g * 2 + m) →₀ ℕ) :
    coeff M (k0 p g m f) = if ∀ c, M (cu g c) = 0 then coeff M f else 0 := by
  have hs := galoisSubstSeries_hasSubst (fun _ => fE p g m) (1 : padicInertiaSubgroup p)
  have hP : galoisSubstSeries p (fun _ => fE p g m) 1 =
      Fin.append (fun j : Fin (g * 2) => (X (ab m j) : padicIntMvPowerSeries p (g * 2 + m))) (fun _ : Fin m => 0) :=
    funext (galoisSubstSeries_cuspEvaluation_eq_append p)
  unfold k0 galoisSubst
  rw [coeff_subst hs]
  simp only [hP, cuspEvaluation_prod_pow_eq_ite_monomial]
  rw [finsum_eq_single _ M]
  · by_cases h : ∀ c, M (cu g c) = 0
    · simp [h]
    · simp [h]
  · intro d hd
    split_ifs
    · rw [coeff_monomial, if_neg (Ne.symm hd), smul_zero]
    · rw [map_zero, smul_zero]

def cuspVariablesZeroHom (g m : ℕ) : padicIntMvPowerSeries p (g * 2 + m) →+* padicIntMvPowerSeries p (g * 2 + m) :=
  galoisSubstRingHom (fun _ => fE p g m) 1

theorem cuspVariablesZeroHom_apply (f : padicIntMvPowerSeries p (g * 2 + m)) : cuspVariablesZeroHom p g m f = k0 p g m f :=
  galoisSubstRingHom_apply _ _ f

theorem k0_val (z : Fin (g * 2 + m) → ℂ_[p]) (hz : ∀ c, z (cu g c) = 0) (f : padicIntMvPowerSeries p (g * 2 + m)) :
    evalPadicIntSeries p z (k0 p g m f) = evalPadicIntSeries p z f := by
  unfold evalPadicIntSeries
  congr 1
  funext M
  rw [k0_coeff]
  split_ifs with h
  · rfl
  · push Not at h
    obtain ⟨c, hc⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ (cu g c)) (by rw [hz, zero_pow hc])]
    simp

theorem k0_mem (k : ℕ) {f : padicIntMvPowerSeries p (g * 2 + m)} (hf : f ∈ padicSeriesMaximalIdeal p (g * 2 + m) ^ k) :
    k0 p g m f ∈ padicSeriesMaximalIdeal p (g * 2 + m) ^ k :=
  galoisSubst_mem_maximalIdeal_pow p _ _ k hf

theorem cuspVariablesZero_pow_handle (j : Fin (g * 2)) (c : ℤ_[p]) :
    k0 p g m (onePlusXPadicPow p (ab m j) c) = onePlusXPadicPow p (ab m j) c := by
  ext M
  rw [k0_coeff]
  split_ifs with h
  · rfl
  · push Not at h
    obtain ⟨c', hc⟩ := h
    rw [coeff_binomialPower_eq_choose, if_neg]
    intro hM
    apply hc
    rw [hM, Finsupp.single_apply, if_neg (handle_index_ne_cusp_index j c')]

theorem cuspVariablesZero_pow_cusp (c : Fin m) (t : ℤ_[p]) : k0 p g m (onePlusXPadicPow p (cu g c) t) = 1 := by
  ext M
  rw [k0_coeff, coeff_one]
  by_cases h0 : M = 0
  · subst h0
    simp only [Finsupp.coe_zero, Pi.zero_apply, implies_true, if_true]
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_padicBinomialPow_eq_one]
  · rw [if_neg h0]
    split_ifs with h
    · rw [coeff_binomialPower_eq_choose, if_neg]
      rw [h c, Finsupp.single_zero]
      exact h0
    · rfl

theorem k0_sub (a a' : padicInertiaSubgroup p → Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) ℤ_[p]) (σ : padicInertiaSubgroup p)
    (h : a σ * fE p g m = fE p g m * a' σ) (f : padicIntMvPowerSeries p (g * 2 + m)) :
    k0 p g m (galoisSubst p a σ f) = galoisSubst p a' σ (k0 p g m f) := by
  apply mvPowerSeries_map_injective (φ := (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p])) (fun _ _ h => Subtype.ext h)
  unfold k0
  rw [map_galoisSubst_eq_subst, map_galoisSubst_eq_subst, map_galoisSubst_eq_subst, map_galoisSubst_eq_subst,
    subst_comp_subst_apply (matrixSubstSeriesOver_hasSubst _ _) (matrixSubstSeriesOver_hasSubst _ _),
    subst_comp_subst_apply (matrixSubstSeriesOver_hasSubst _ _) (matrixSubstSeriesOver_hasSubst _ _)]
  congr 1
  funext i
  rw [matrixSubstSeriesOver_comp, matrixSubstSeriesOver_comp, h]

theorem coeff_single_one_padic_pow {d : ℕ} (j k : Fin d) (c : ℤ_[p]) :
    coeff (Finsupp.single k 1) (onePlusXPadicPow p j c) = if j = k then c else 0 := by
  rw [coeff_binomialPower_eq_choose]
  by_cases hjk : j = k
  · subst hjk
    simp
  · rw [if_neg hjk, if_neg]
    rw [Finsupp.single_apply, if_neg (Ne.symm hjk), Finsupp.single_zero]
    exact Finsupp.single_ne_zero.2 one_ne_zero

theorem fQ_coeff_single_one (c : Fin (g * 2) → ℤ_[p]) (k : Fin (g * 2)) :
    coeff (Finsupp.single (ab m k) 1) (fQ p g m c) = c k := by
  have key : ∀ s : Finset (Fin (g * 2)),
      coeff (Finsupp.single (ab m k) 1) (∏ j ∈ s, onePlusXPadicPow p (ab m j) (c j)) = (if k ∈ s then c k else 0) ∧
      coeff 0 (∏ j ∈ s, onePlusXPadicPow p (ab m j) (c j)) = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [coeff_one]
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, coeff_single_one_mul₂, coeff_zero_mul_padicInt_series, ih.1, ih.2, coeff_single_one_padic_pow,
        coeff_zero_eq_constantCoeff_apply, constantCoeff_padicBinomialPow_eq_one]
      refine ⟨?_, by ring⟩
      by_cases hjk : j = k
      · subst hjk
        simp [hj]
      · have : (ab m j = ab m k) ↔ j = k := ⟨fun h => Fin.castAdd_injective _ _ h, fun h => h ▸ rfl⟩
        simp [this, hjk, Finset.mem_insert, Ne.symm hjk]
  have := (key Finset.univ).1
  simpa [fQ] using this

theorem fQ_add_eq_mul (c c' : Fin (g * 2) → ℤ_[p]) : fQ p g m (c + c') = fQ p g m c * fQ p g m c' := by
  simp only [fQ, Pi.add_apply, binomialPower_add, Finset.prod_mul_distrib]

theorem fQ_zero_eq_one : fQ p g m 0 = 1 := by
  simp only [fQ, Pi.zero_apply, binomialPower_zero, Finset.prod_const_one]

end
end AbsoluteGrothendieck.MagnusFoxCusps.FoxCalculus
