import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.FormalGroupLawTaylor.TaylorMap

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities AbsoluteGrothendieck.MultivariableSenOperator.Leaf AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.UltrametricPolydiscs
  MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G}

theorem currySeries_inL {g : ℕ} (f : MvPowerSeries (Fin g) Cp) : cur (inL f) = C f := curry_subst_X_inl f

theorem curveDerivation_eq_sum_pderiv (D : FormalLogarithmData S) (f : S.PS) : D.ds f = ∑ i, D.dX i * pderiv (R := Cp) i f :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.dprime_apply D.dX f

theorem inL_sum_mul {g : ℕ} (a b : Fin g → MvPowerSeries (Fin g) Cp) :
    inL (∑ i, a i * b i) = ∑ i, inL (a i) * inL (b i) := by
  have hL : HasSubst (fun i : Fin g => (X (Sum.inl i) : MvPowerSeries (Fin g ⊕ Fin g) Cp)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  unfold inL
  rw [← substAlgHom_apply hL, map_sum]
  simp only [map_mul, substAlgHom_apply]

def leftVariableDerivation (D : FormalLogarithmData S) (h : MvPowerSeries (Fin S.g ⊕ Fin S.g) Cp) :
    MvPowerSeries (Fin S.g ⊕ Fin S.g) Cp :=
  ∑ i, inL (D.dX i) * pderiv (R := Cp) (Sum.inl i) h

theorem coeff_currySeries_leftDerivation (D : FormalLogarithmData S) (h : MvPowerSeries (Fin S.g ⊕ Fin S.g) Cp) (I : Fin S.g →₀ ℕ) :
    coeff I (cur (leftVariableDerivation D h)) = D.ds (coeff I (cur h)) := by
  unfold leftVariableDerivation
  rw [← curryRingHom_apply, map_sum, map_sum, curveDerivation_eq_sum_pderiv]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, curryRingHom_apply, curryRingHom_apply, currySeries_inL, coeff_C_mul, coeff_currySeries_pderiv_inl]

theorem dsL_add (D : FormalLogarithmData S) (h h' : MvPowerSeries (Fin S.g ⊕ Fin S.g) Cp) :
    leftVariableDerivation D (h + h') = leftVariableDerivation D h + leftVariableDerivation D h' := by
  unfold leftVariableDerivation
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, mul_add]

theorem dsL_inL (D : FormalLogarithmData S) (y : S.PS) : leftVariableDerivation D (inL y) = inL (D.ds y) := by
  rw [curveDerivation_eq_sum_pderiv, inL_sum_mul]
  unfold leftVariableDerivation
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  unfold inL
  exact pderiv_subst_X Sum.inl Sum.inl_injective y i

theorem dsL_inR (D : FormalLogarithmData S) (y : S.PS) : leftVariableDerivation D (inR y) = 0 := by
  unfold leftVariableDerivation
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold inR
  rw [pderiv_subst_X_out Sum.inr y (Sum.inl i) (fun s h => Sum.inr_ne_inl h), mul_zero]

theorem dsL_chain (D : FormalLogarithmData S) (u : Fin S.g → MvPowerSeries (Fin S.g ⊕ Fin S.g) Cp)
    (hu : ∀ k, constantCoeff (u k) = 0) (y : S.PS) :
    leftVariableDerivation D (subst u y) = ∑ k, subst u (pderiv (R := Cp) k y) * leftVariableDerivation D (u k) := by
  have hs : HasSubst u := hasSubst_of_constantCoeff_zero hu
  unfold leftVariableDerivation
  simp only [AbsoluteGrothendieck.SenFunctionGaussPoints.U.SubstChainRule.pderiv_subst_eq_sum hs, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem curveDerivation_curveLog_of_Pds (D : FormalLogarithmData S) (hP : D.Pds) (j : Fin S.g) :
    D.ds (D.l j) = if j = 0 then 1 else 0 := by
  refine Fin.cases ?_ (fun m => ?_) j
  · rw [if_pos rfl]; exact hP.2.2.2.1
  · rw [if_neg (Fin.succ_ne_zero m)]; exact hP.2.2.2.2.1 m

theorem leftDerivation_groupLaw (D : FormalLogarithmData S) (hP : D.Pds) (k : Fin S.g) :
    leftVariableDerivation D (D.FormalGroupLawOfLog k) = subst D.FormalGroupLawOfLog (D.dX k) := by
  have e1 : leftVariableDerivation D (D.FormalGroupLawOfLog k) = ∑ j, subst (fun j : Fin S.g => inL (D.l j) + inR (D.l j))
      (pderiv (R := Cp) j (D.li k)) * leftVariableDerivation D (inL (D.l j) + inR (D.l j)) :=
    dsL_chain D _ (constantCoeff_inL_log_add_inR_log D) (D.li k)
  rw [e1, Finset.sum_eq_single (0 : Fin S.g)]
  · rw [dsL_add, dsL_inL, dsL_inR, add_zero, curveDerivation_curveLog_of_Pds D hP, if_pos rfl]
    have h1 : inL (1 : S.PS) = 1 := by
      unfold inL
      rw [← substAlgHom_apply (hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _), map_one]
    rw [h1, mul_one]
    show _ = subst D.FormalGroupLawOfLog (subst D.l (pderiv (R := Cp) (0 : Fin S.g) (D.li k)))
    rw [subst_comp_subst_apply (curve_hasSubst_curveLog D) (hasSubst_groupLaw D)]
    simp only [subst_groupLaw_curveLog]
  · intro j _ hj
    rw [dsL_add, dsL_inL, dsL_inR, add_zero, curveDerivation_curveLog_of_Pds D hP, if_neg hj]
    have h0 : inL (0 : S.PS) = 0 := by
      unfold inL
      rw [← substAlgHom_apply (hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _), map_zero]
    rw [h0, mul_zero]
  · intro h0; exact absurd (Finset.mem_univ _) h0

theorem taylorCoeff_curveDerivation_comm (D : FormalLogarithmData S) (hP : D.Pds) (f : S.PS) (I : Fin S.g →₀ ℕ) :
    D.TranslateCoefficient I (D.ds f) = D.ds (D.TranslateCoefficient I f) := by
  show coeff I (cur (subst D.FormalGroupLawOfLog (D.ds f))) = D.ds (coeff I (cur (subst D.FormalGroupLawOfLog f)))
  rw [← coeff_currySeries_leftDerivation, dsL_chain D D.FormalGroupLawOfLog (constantCoeff_groupLaw D) f, curveDerivation_eq_sum_pderiv, ← substAlgHom_apply (hasSubst_groupLaw D),
    map_sum]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, leftDerivation_groupLaw D hP, substAlgHom_apply, substAlgHom_apply, mul_comm]

end

end AbsoluteGrothendieck.TiltCurvesLeaf
