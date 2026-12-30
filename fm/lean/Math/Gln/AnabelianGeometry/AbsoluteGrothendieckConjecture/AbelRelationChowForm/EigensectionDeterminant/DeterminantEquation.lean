import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.EigensectionDeterminant.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenDeterminant.LeibnizRule

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant
open AbsoluteGrothendieck.L0 PowerSeries Matrix AbsoluteGrothendieck.SenSplittingMarkedGroup.SenDeterminant
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC]

theorem sum_adjugate_mul_eq_det {R : ℕ} (V : Matrix (Fin R) (Fin R) (PowerSeries CC)) (j : Fin R) :
    ∑ i, V.adjugate j i * V i j = V.det := by
  have h := congrFun (congrFun (Matrix.adjugate_mul V) j) j
  rw [Matrix.mul_apply] at h
  rw [h, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]

theorem det_sol {R : ℕ} (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (x : Fin R → CC)
    (w : Fin R → Fin R → PowerSeries CC) (hw : ∀ i r, ThetaConnection T (w i) r = (1 + C (x i) * X) * w i r) :
    solvesRegularSingularOde T.trace R (∑ i, x i) (Matrix.of w).det := by
  set V : Matrix (Fin R) (Fin R) (PowerSeries CC) := (Matrix.of w).transpose with hV
  have hdet : V.det = (Matrix.of w).det := Matrix.det_transpose _
  set Dd : PowerSeries CC → PowerSeries CC := fun f => X * derivative (R := CC) f with hDd
  have hadd : ∀ f g, Dd (f + g) = Dd f + Dd g := fun f g => by simp only [hDd, map_add, mul_add]
  have hmul : ∀ f g, Dd (f * g) = Dd f * g + f * Dd g := fun f g => by
    simp only [hDd, Derivation.leibniz, smul_eq_mul]; ring
  have h1 := derivation_det_eq_sum_updateCol Dd hadd hmul V
  have hcol : ∀ j i, Dd (V i j) = (1 + C (x j) * X) * V i j - (T * V) i j := by
    intro j i
    have e := hw j i
    simp only [ThetaConnection] at e
    have e2 : (T * V) i j = T.mulVec (w j) i := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, hV, Matrix.transpose_apply, Matrix.of_apply]
    simp only [hDd, hV, Matrix.transpose_apply, Matrix.of_apply] at e2 ⊢
    rw [e2]
    linear_combination e
  have h2 : ∀ j, (updateCol V j (fun i => Dd (V i j))).det =
      (1 + C (x j) * X) * V.det - (updateCol V j (fun i => (T * V) i j)).det := by
    intro j
    rw [col_adj, col_adj, ← sum_adjugate_mul_eq_det V j, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcol j i]; ring
  have h3 : ∑ j : Fin R, (1 + C (x j) * X) = C (R : CC) + C (∑ i, x i) * X := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, map_sum, Finset.sum_mul, map_natCast]
  unfold solvesRegularSingularOde
  rw [← hdet]
  change Dd V.det + _ = _
  rw [h1, Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_sub_distrib, sum_det_updateCol_mul_eq_trace_mul_det, ← Finset.sum_mul, h3]
  ring

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant
