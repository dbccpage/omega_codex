import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.EigenvaluesOnTranslate
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.EigensectionSubspace.HolomorphicVectors

namespace AbsoluteGrothendieck.TransportRankOne.FormDescentKernel
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0
  AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂ AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem row_kills_eigensection {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ} {β : (Fin h → ℤ_[p]) → CC}
    (H : holomorphicClosureProperties₂ β) (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (δ : Fin R → PowerSeries CC)
    (hδ : ∀ r, Hol β (δ r))
    (hrow : ∀ r, PowerSeries.X * PowerSeries.derivative (R := CC) (δ r) = ∑ l, T l r * δ l)
    (x : CC) (hx : ¬ Eqv β 0 x) (w : Fin R → PowerSeries CC) (hw : IsEig β T x w) : δ ⬝ᵥ w = 0 := by
  have hf : Hol β (δ ⬝ᵥ w) := hol_sum_of_closure H _ fun r => H.mul (hδ r) (hw.1 r)
  have h1 : PowerSeries.X * PowerSeries.derivative (R := CC) (δ ⬝ᵥ w) =
      (1 + PowerSeries.C x * PowerSeries.X) * (δ ⬝ᵥ w) := by
    have e1 : ∑ r, w r * ∑ l, T l r * δ l = ∑ l, δ l * T.mulVec w l := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => by ring
    calc PowerSeries.X * PowerSeries.derivative (R := CC) (δ ⬝ᵥ w)
        = ∑ r, δ r * (PowerSeries.X * PowerSeries.derivative (R := CC) (w r)) + ∑ r, w r * ∑ l, T l r * δ l := by
          rw [dotProduct, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← hrow, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          ring
      _ = ∑ r, δ r * ThetaConnection T w r := by
          rw [e1, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun r _ => by rw [ThetaConnection, mul_add]
      _ = _ := by
          rw [dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ => by rw [hw.2 r]; ring
  obtain ⟨c, hc⟩ := H.ode x (δ ⬝ᵥ w) PowerSeries.X PowerSeries.X_ne_zero (by
    rw [PowerSeries.derivative_X]
    linear_combination h1)
  by_contra hne
  have he : δ ⬝ᵥ w = es x * (PowerSeries.C c * PowerSeries.X) := by rw [hc]; ring
  refine hx (H.eqv x (PowerSeries.C c * PowerSeries.X) (fun h0 => hne ?_) (H.mul (H.C c) H.X) (he ▸ hf))
  rw [he, h0, mul_zero]

theorem eigensectionsInKernelDelta_eq_of_row {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ} {β : (Fin h → ℤ_[p]) → CC}
    (H : holomorphicClosureProperties₂ β) (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (δ : Fin R → PowerSeries CC)
    (hδ : ∀ r, Hol β (δ r))
    (hrow : ∀ r, PowerSeries.X * PowerSeries.derivative (R := CC) (δ r) = ∑ l, T l r * δ l)
    (x : CC) (hx : ¬ Eqv β 0 x) : EigensectionsInKernelDelta p β T δ x = Eig β T x := by
  unfold EigensectionsInKernelDelta Eig
  congr 1
  ext w
  exact ⟨fun h => h.1, fun h => ⟨h, row_kills_eigensection H T δ hδ hrow x hx w h⟩⟩

end
end AbsoluteGrothendieck.TransportRankOne.FormDescentKernel
