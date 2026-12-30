import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.LeafStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.NormalFormUniqueness

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G} (D : FormalLogarithmData S)

theorem constantCoeff_formalLog₂ (i : Fin S.g) : constantCoeff (D.l i) = 0 := D.coord.1 i

theorem hasSubst_curveLog : HasSubst D.l := hasSubst_of_constantCoeff_zero D.coord.1

theorem hasSubst_curveLogInv : HasSubst D.li := hasSubst_of_constantCoeff_zero D.inverse_constantCoeff

theorem subst_curveLog_subst_curveLogInv (f : S.PS) : subst D.l (subst D.li f) = f := by
  rw [subst_comp_subst_apply (hasSubst_curveLogInv D) (hasSubst_curveLog D)]
  have : (fun s : Fin S.g => subst D.l (D.li s)) = (X : Fin S.g → S.PS) := funext D.subst_inverse_right
  rw [this, subst_self]
  rfl

theorem subst_curveLogInv_subst_curveLog (f : S.PS) : subst D.li (subst D.l f) = f := by
  rw [subst_comp_subst_apply (hasSubst_curveLog D) (hasSubst_curveLogInv D)]
  have : (fun s : Fin S.g => subst D.li (D.l s)) = (X : Fin S.g → S.PS) := funext D.subst_inverse_left
  rw [this, subst_self]
  rfl

theorem subst_eq_iff (f g : S.PS) : subst D.li f = g ↔ f = subst D.l g := by
  constructor
  · rintro rfl; exact (subst_curveLog_subst_curveLogInv D f).symm
  · rintro rfl; exact subst_curveLogInv_subst_curveLog D g

theorem subst_C_mul_log_eq_subst_rescale (c : Cp) (f : S.PS) :
    subst (fun j : Fin S.g => (C c * D.l j : S.PS)) f =
      subst D.l (rescale (fun _ : Fin S.g => c) f) := by
  rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X _) (hasSubst_curveLog D)]
  congr 1
  funext j
  rw [Pi.smul_apply', smul_eq_C_mul, subst_mul (hasSubst_curveLog D), subst_C, subst_X (hasSubst_curveLog D)]

theorem rescale_expLin (c : Cp) (lam : Fin S.g → Cp) :
    rescale (fun _ : Fin S.g => c) (S.expLin lam) = S.expLin (fun i => c * lam i) := by
  ext I
  rw [coeff_rescale, aedeca_coeff_expLin, aedeca_coeff_expLin,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero c), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_pow, mul_div_assoc]

theorem subst_smul_expLin (c : Cp) (lam : Fin S.g → Cp) :
    subst (fun j : Fin S.g => (C c * D.l j : S.PS)) (S.expLin lam) =
      subst D.l (S.expLin (fun i => c * lam i)) := by
  rw [subst_C_mul_log_eq_subst_rescale, rescale_expLin]

end

end AbsoluteGrothendieck.TiltCurvesLeaf
