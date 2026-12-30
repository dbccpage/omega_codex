import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.FormalGroupLawTaylor.GroupLaw

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities AbsoluteGrothendieck.MultivariableSenOperator.Leaf AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.UltrametricPolydiscs
  MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G}

theorem constantCoeff_inL_log_add_inR_log (D : FormalLogarithmData S) (j : Fin S.g) : constantCoeff (inL (D.l j) + inR (D.l j)) = 0 := by
  rw [map_add, cc_inL, cc_inR, D.coord.1 j, add_zero]

theorem hasSubst_inL_curveLog_add_inR_curveLog (D : FormalLogarithmData S) : HasSubst (fun j : Fin S.g => inL (D.l j) + inR (D.l j)) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_inL_log_add_inR_log D)

theorem constantCoeff_groupLaw (D : FormalLogarithmData S) (i : Fin S.g) : constantCoeff (D.FormalGroupLawOfLog i) = 0 := by
  show constantCoeff (subst (fun j : Fin S.g => inL (D.l j) + inR (D.l j)) (D.li i)) = 0
  rw [cc_subst _ (constantCoeff_inL_log_add_inR_log D), D.inverse_constantCoeff i]

theorem hasSubst_groupLaw (D : FormalLogarithmData S) : HasSubst D.FormalGroupLawOfLog := hasSubst_of_constantCoeff_zero (constantCoeff_groupLaw D)
theorem curve_hasSubst_curveLog (D : FormalLogarithmData S) : HasSubst D.l := hasSubst_of_constantCoeff_zero D.coord.1
theorem hasSubst_logInverse (D : FormalLogarithmData S) : HasSubst D.li := hasSubst_of_constantCoeff_zero D.inverse_constantCoeff

theorem subst_groupLaw_curveLog (D : FormalLogarithmData S) (j : Fin S.g) : subst D.FormalGroupLawOfLog (D.l j) = inL (D.l j) + inR (D.l j) := by
  calc subst D.FormalGroupLawOfLog (D.l j) =
      subst (fun i => subst (fun j : Fin S.g => inL (D.l j) + inR (D.l j)) (D.li i)) (D.l j) := rfl
    _ = subst (fun j : Fin S.g => inL (D.l j) + inR (D.l j)) (subst D.li (D.l j)) :=
      (subst_comp_subst_apply (hasSubst_logInverse D) (hasSubst_inL_curveLog_add_inR_curveLog D) _).symm
    _ = _ := by rw [D.subst_inverse_left, subst_X (hasSubst_inL_curveLog_add_inR_curveLog D)]

theorem subst_groupLaw_eq_subst_add_curveLogInv {τ : Type} [Fintype τ] (D : FormalLogarithmData S) (E : Fin S.g ⊕ Fin S.g → MvPowerSeries τ Cp)
    (hE : ∀ k, constantCoeff (E k) = 0) (i : Fin S.g) :
    subst E (D.FormalGroupLawOfLog i) = subst (fun j => subst (fun k => E (Sum.inl k)) (D.l j) +
      subst (fun k => E (Sum.inr k)) (D.l j)) (D.li i) := by
  have hE' : HasSubst E := hasSubst_of_constantCoeff_zero hE
  show subst E (subst (fun j : Fin S.g => inL (D.l j) + inR (D.l j)) (D.li i)) = _
  rw [subst_comp_subst_apply (hasSubst_inL_curveLog_add_inR_curveLog D) hE']
  congr 1
  funext j
  rw [subst_add hE']
  unfold inL inR
  rw [subst_subst_X Sum.inl E hE, subst_subst_X Sum.inr E hE]

theorem groupLaw_subst_X_zero (D : FormalLogarithmData S) (i : Fin S.g) :
    subst (Sum.elim (fun s : Fin S.g => (X s : S.PS)) (fun _ => 0)) (D.FormalGroupLawOfLog i) = X i := by
  rw [subst_groupLaw_eq_subst_add_curveLogInv D _ (fun k => by cases k <;> simp)]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have e : ∀ j, subst (fun k : Fin S.g => (X k : S.PS)) (D.l j) +
      subst (fun _ : Fin S.g => (0 : S.PS)) (D.l j) = D.l j := by
    intro j
    rw [subst_zero_family_eq_C_constantCoeff, D.coord.1 j, map_zero, add_zero,
      show (fun k : Fin S.g => (X k : S.PS)) = X from rfl, subst_self]
    rfl
  simp only [e]
  exact D.subst_inverse_right i

theorem groupLaw_subst_zero_X (D : FormalLogarithmData S) (i : Fin S.g) :
    subst (Sum.elim (fun _ => 0) (fun s : Fin S.g => (X s : S.PS))) (D.FormalGroupLawOfLog i) = X i := by
  rw [subst_groupLaw_eq_subst_add_curveLogInv D _ (fun k => by cases k <;> simp)]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have e : ∀ j, subst (fun _ : Fin S.g => (0 : S.PS)) (D.l j) +
      subst (fun k : Fin S.g => (X k : S.PS)) (D.l j) = D.l j := by
    intro j
    rw [subst_zero_family_eq_C_constantCoeff, D.coord.1 j, map_zero, zero_add,
      show (fun k : Fin S.g => (X k : S.PS)) = X from rfl, subst_self]
    rfl
  simp only [e]
  exact D.subst_inverse_right i

end

end AbsoluteGrothendieck.TiltCurvesLeaf
