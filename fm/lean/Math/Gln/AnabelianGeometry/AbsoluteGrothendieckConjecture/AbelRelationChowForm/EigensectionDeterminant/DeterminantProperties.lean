import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.EigensectionDeterminant.DeterminantEquation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.EigensectionDeterminant.DifferentialEquation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.HolomorphicValues.ConvergentSolution

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant
open AbsoluteGrothendieck.L0 PowerSeries Matrix
noncomputable section

section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h : ℕ}

theorem holR_det {β : (Fin h → ℤ_[p]) → CC} {r : ℝ} (h0 : β 0 = 0)
    (hc : ∀ f g, IsHolomorphicOverRadius β r f → IsHolomorphicOverRadius β r g → IsHolomorphicOverRadius β r (f + g) ∧ IsHolomorphicOverRadius β r (f * g)) {R : ℕ}
    (M : Matrix (Fin R) (Fin R) (PowerSeries CC)) (hM : ∀ i j, IsHolomorphicOverRadius β r (M i j)) : IsHolomorphicOverRadius β r M.det := by
  have hC : ∀ c : CC, IsHolomorphicOverRadius β r (C c) := fun c =>
    ⟨{0}, fun _ => C c, by simp [h0, expSeries_zero₅], fun _ _ => AbsoluteGrothendieck.PointsSpecialisationsForms.Hv.conv_powerSeries_C r c⟩
  rw [Matrix.det_apply']
  refine Finset.sum_induction _ (IsHolomorphicOverRadius β r) (fun a b ha hb => (hc a b ha hb).1) (by simpa using hC 0)
    fun σ _ => (hc _ _ ?_ ?_).2
  · have e : ((Equiv.Perm.sign σ : ℤ) : PowerSeries CC) = C ((Equiv.Perm.sign σ : ℤ) : CC) := by
      rw [map_intCast]
    rw [e]; exact hC _
  · exact Finset.prod_induction _ (IsHolomorphicOverRadius β r) (fun a b ha hb => (hc a b ha hb).2) (by simpa using hC 1)
      fun i _ => hM _ _

theorem det_facts {β : (Fin h → ℤ_[p]) → CC} (h0 : β 0 = 0)
    (hc : ∀ r, 0 < r → ∀ f g, IsHolomorphicOverRadius β r f → IsHolomorphicOverRadius β r g → IsHolomorphicOverRadius β r (f + g) ∧ IsHolomorphicOverRadius β r (f * g)) {R : ℕ}
    {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {x : Fin R → CC} {w : Fin R → Fin R → PowerSeries CC}
    (hE : EigBasis p β T x w) :
    Hol β (Matrix.of w).det ∧ (∃ A, Hol β A ∧ (Matrix.of w).det * A = X ^ R) ∧ (Matrix.of w).det ≠ 0 ∧
      solvesRegularSingularOde T.trace R (∑ i, x i) (Matrix.of w).det := by
  obtain ⟨⟨_, _, hEig, A1, A2, hA, _, hA2⟩, hdet, _⟩ := hE
  refine ⟨fun r hr => holR_det h0 (hc r hr) _ fun i j => (hEig i).1 j r hr,
    ⟨A2.det, fun r hr => holR_det h0 (hc r hr) _ fun i j => (hA i j).2 r hr, ?_⟩, hdet,
    det_sol T x w fun i j => (hEig i).2 j⟩
  have e := congrArg Matrix.det hA2
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, Matrix.det_mul,
    Matrix.det_transpose] at e
  exact e.symm

end
end
end AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant
