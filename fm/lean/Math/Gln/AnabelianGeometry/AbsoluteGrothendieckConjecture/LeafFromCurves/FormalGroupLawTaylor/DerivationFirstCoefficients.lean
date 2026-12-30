import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.FormalGroupLawTaylor.DerivationCommutes

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities AbsoluteGrothendieck.MultivariableSenOperator.Leaf AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.UltrametricPolydiscs
  MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G}

section
variable {R σ τ : Type} [CommRing R] [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ]
theorem coeff_single_curry_eq_constantCoeff_pderiv (f : MvPowerSeries (σ ⊕ τ) R) (t : τ) :
    coeff (Finsupp.single t 1) (cur f) = constantCoeff (cur (pderiv (R := R) (Sum.inr t) f)) :=
  (curveGivesTower_holds₃ R σ τ).2.2.2.2.2.2.2 f t
end

theorem constantCoeff_sumElim_X_zero : ∀ k : Fin S.g ⊕ Fin S.g, constantCoeff
    (Sum.elim (fun s : Fin S.g => (X s : S.PS)) (fun _ : Fin S.g => 0) k) = 0 := by
  intro k; cases k <;> simp

theorem E0_A (D : FormalLogarithmData S) (j : Fin S.g) :
    subst (Sum.elim (fun s : Fin S.g => (X s : S.PS)) (fun _ => 0)) (inL (D.l j) + inR (D.l j)) =
      D.l j := by
  rw [subst_add (hasSubst_of_constantCoeff_zero constantCoeff_sumElim_X_zero), subst_inL _ constantCoeff_sumElim_X_zero,
    subst_inR _ constantCoeff_sumElim_X_zero]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [subst_zero_family_eq_C_constantCoeff, D.coord.1 j, map_zero, add_zero,
    show (fun k : Fin S.g => (X k : S.PS)) = X from rfl, subst_self]
  rfl

theorem pderiv_inr_inL_log_add_inR_log (D : FormalLogarithmData S) (i j : Fin S.g) :
    pderiv (R := Cp) (Sum.inr i) (inL (D.l j) + inR (D.l j)) = inR (pderiv (R := Cp) i (D.l j)) := by
  rw [map_add]
  unfold inL inR
  rw [pderiv_subst_X_out Sum.inl _ _ (fun s h => Sum.inl_ne_inr h),
    pderiv_subst_X Sum.inr Sum.inr_injective, zero_add]

theorem taylorCoeff_single_eq_sum_pderiv (D : FormalLogarithmData S) (i : Fin S.g) (f : S.PS) :
    D.TranslateCoefficient (Finsupp.single i 1) f = ∑ k, pderiv (R := Cp) k f * ∑ j, subst D.l (pderiv (R := Cp) j (D.li k)) *
      C (coeff (Finsupp.single i 1) (D.l j)) := by
  have hE := hasSubst_of_constantCoeff_zero (constantCoeff_sumElim_X_zero (S := S))
  show coeff (Finsupp.single i 1) (cur (subst D.FormalGroupLawOfLog f)) = _
  rw [coeff_single_curry_eq_constantCoeff_pderiv, constantCoeff_curry_eq_subst, AbsoluteGrothendieck.SenFunctionGaussPoints.U.SubstChainRule.pderiv_subst_eq_sum (hasSubst_groupLaw D), ← substAlgHom_apply hE, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, substAlgHom_apply, substAlgHom_apply, subst_comp_subst_apply (hasSubst_groupLaw D) hE]
  simp only [groupLaw_subst_X_zero]
  rw [subst_self]
  congr 1
  show subst _ (pderiv (R := Cp) (Sum.inr i)
    (subst (fun j : Fin S.g => inL (D.l j) + inR (D.l j)) (D.li k))) = _
  rw [AbsoluteGrothendieck.SenFunctionGaussPoints.U.SubstChainRule.pderiv_subst_eq_sum (hasSubst_inL_curveLog_add_inR_curveLog D), ← substAlgHom_apply hE, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, substAlgHom_apply, substAlgHom_apply, subst_comp_subst_apply (hasSubst_inL_curveLog_add_inR_curveLog D) hE]
  simp only [E0_A, pderiv_inr_inL_log_add_inR_log]
  rw [subst_inR _ constantCoeff_sumElim_X_zero]
  simp only [Sum.elim_inr]
  rw [subst_zero_family_eq_C_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]
  simp

theorem exists_derivation_eq_sum_taylorCoeff_single (D : FormalLogarithmData S) : ∃ w : Fin S.g → Cp, ∀ f : S.PS,
    D.ds f = ∑ i : Fin S.g, C (w i) * D.TranslateCoefficient (Finsupp.single i 1) f := by
  set M : Matrix (Fin S.g) (Fin S.g) Cp :=
    Matrix.of fun a b : Fin S.g => coeff (Finsupp.single b 1) (D.l a) with hM
  have hinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M D.coord.2
  refine ⟨fun i => M⁻¹ i 0, fun f => ?_⟩
  have hdX : ∀ k, D.dX k = ∑ j, subst D.l (pderiv (R := Cp) j (D.li k)) *
      ∑ i, C (coeff (Finsupp.single i 1) (D.l j)) * C (M⁻¹ i 0) := by
    intro k
    have e : ∀ j, ∑ i, C (coeff (Finsupp.single i 1) (D.l j)) * C (M⁻¹ i 0) =
        (C ((M * M⁻¹) j 0) : S.PS) := by
      intro j
      rw [Matrix.mul_apply, map_sum]
      simp only [map_mul, hM, Matrix.of_apply]
    simp only [e, hinv, Matrix.one_apply]
    rw [Finset.sum_eq_single (0 : Fin S.g)]
    · simp; rfl
    · intro j _ hj; simp [hj]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  rw [curveDerivation_eq_sum_pderiv]
  simp only [taylorCoeff_single_eq_sum_pderiv, hdX, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

end

end AbsoluteGrothendieck.TiltCurvesLeaf
