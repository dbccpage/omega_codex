import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.LogarithmCoordinates.MultiplicationByPAndUnits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.ChainRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionIdentities.Derivation

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.MultivariableSenOperator.Leaf AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G} (D : FormalLogarithmData S)

theorem curveDerivation_apply (f : S.PS) : D.ds f = ∑ i, D.dX i * pderiv (R := Cp) i f := by
  classical
  have hs : ∀ s : Finset (Fin S.g), (∑ i ∈ s, D.dX i • powerSeriesPartialDeriv (C' := Cp) i :
      Derivation Cp S.PS S.PS) f = ∑ i ∈ s, D.dX i * pderiv (R := Cp) i f := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has, Derivation.add_apply, ih,
        Derivation.smul_apply, smul_eq_mul]
      rfl
  rw [FormalLogarithmData.ds, vectorFieldDerivation, hs]

theorem curveDerivation_subst {a : Fin S.g → S.PS} (ha0 : ∀ s, constantCoeff (a s) = 0) (f : S.PS) :
    D.ds (subst a f) = ∑ j, subst a (pderiv (R := Cp) j f) * D.ds (a j) := by
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  rw [curveDerivation_apply]
  simp_rw [restriction_chain ha ha0, curveDerivation_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem subst_l_zero : subst D.l (0 : S.PS) = 0 := by
  rw [← coe_substAlgHom (hasSubst_curveLog D), map_zero]

theorem subst_l_one : subst D.l (1 : S.PS) = 1 := by
  rw [← coe_substAlgHom (hasSubst_curveLog D), map_one]

theorem curveDerivation_curveLog (k : Fin S.g) : D.ds (D.l k) = if k = 0 then 1 else 0 := by
  have key := restriction_chain (hasSubst_curveLogInv D) D.inverse_constantCoeff (0 : Fin S.g) (D.l k)
  rw [D.subst_inverse_left] at key
  have h2 := congrArg (subst D.l) key
  rw [← coe_substAlgHom (hasSubst_curveLog D), map_sum] at h2
  simp_rw [map_mul, coe_substAlgHom, subst_curveLog_subst_curveLogInv] at h2
  rw [curveDerivation_apply]
  have h3 : ∑ i, D.dX i * pderiv (R := Cp) i (D.l k) = subst D.l (pderiv (R := Cp) 0 (X k : S.PS)) := by
    rw [h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [FormalLogarithmData.dX, mul_comm]
  rw [h3]
  by_cases h : k = 0
  · subst h; rw [pderiv_X_self, subst_l_one, if_pos rfl]
  · rw [pderiv_X_of_ne h, subst_l_zero, if_neg h]

theorem curveDerivation_subst_curveLog (f : S.PS) : D.ds (subst D.l f) = subst D.l (pderiv (R := Cp) (0 : Fin S.g) f) := by
  rw [curveDerivation_subst D (constantCoeff_formalLog₂ D), Finset.sum_eq_single (0 : Fin S.g)]
  · rw [curveDerivation_curveLog, if_pos rfl, mul_one]
  · intro j _ hj
    rw [curveDerivation_curveLog, if_neg hj, mul_zero]
  · simp

theorem curveDerivation_unitSeries (a : padicRationalSpace p S.h) : D.ds (D.ua a) = C (S.be a) * D.ua a := by
  rw [FormalLogarithmData.ua, curveDerivation_subst_curveLog, pderiv_expLin, subst_mul (hasSubst_curveLog D), subst_C]
  have hlin : S.lin a 0 = S.be a := by simp [W4Base.lin]
  rw [hlin]

theorem subst_pSeries_subst_curveLog (g : S.PS) :
    subst D.pp (subst D.l g) = subst D.l (rescale (fun _ : Fin S.g => (p : Cp)) g) := by
  rw [subst_comp_subst_apply (hasSubst_curveLog D) (hasSubst_mulByPrime D), funext (subst_pSeries_curveLog D), subst_C_mul_log_eq_subst_rescale]

theorem curveDerivation_subst_pSeries (f : S.PS) : D.ds (subst D.pp f) = C (p : Cp) * subst D.pp (D.ds f) := by
  obtain ⟨g, rfl⟩ : ∃ g, f = subst D.l g := ⟨_, (subst_curveLog_subst_curveLogInv D f).symm⟩
  rw [subst_pSeries_subst_curveLog, curveDerivation_subst_curveLog, curveDerivation_subst_curveLog, subst_pSeries_subst_curveLog, pderiv_rescale,
    subst_mul (hasSubst_curveLog D), subst_C]

end

end AbsoluteGrothendieck.TiltCurvesLeaf
