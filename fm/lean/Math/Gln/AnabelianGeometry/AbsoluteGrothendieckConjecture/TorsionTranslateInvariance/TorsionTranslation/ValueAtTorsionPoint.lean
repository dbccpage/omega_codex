import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslation.TaylorSeriesRepresentation

namespace AbsoluteGrothendieck.W72.TorsionTranslation
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC] {p : ℕ} [Fact p.Prime]
  {h : ℕ}

theorem val_eq_sum_of_rep {β : (Fin h → ℤ_[p]) → CC} {ψ : AddChar (Fin h → ℤ_[p]) CC} {r0 : ℝ}
    (hz0 : ∀ r, r0 ≤ r → ∀ T g, Rep β r 0 T g → ∑ a ∈ T, ψ a * PowerSeries.constantCoeff (g a) = 0)
    {F : PowerSeries CC} (hF : Hol β F) (hv : ValAt β ψ F (val β ψ F)) {r : ℝ} (hr0 : r0 ≤ r) (hr : 0 < r)
    {T : Finset (Fin h → ℤ_[p])} {g : (Fin h → ℤ_[p]) → PowerSeries CC} (hR : Rep β r F T g) :
    val β ψ F = ∑ a ∈ T, ψ a * PowerSeries.constantCoeff (g a) := by
  classical
  obtain ⟨r1, hr1⟩ := hv
  obtain ⟨T', g', hR'⟩ := hF (max r r1) (lt_of_lt_of_le hr (le_max_left _ _))
  have e1 := hr1 (max r r1) (le_max_right _ _) T' g' hR'
  let u : (Fin h → ℤ_[p]) → PowerSeries CC := fun a =>
    (if a ∈ T then g a else 0) - (if a ∈ T' then g' a else 0)
  have hE : ∀ a, es (β a) * u a = (if a ∈ T then es (β a) * g a else 0) -
      (if a ∈ T' then es (β a) * g' a else 0) := fun a => by
    simp only [u]; split_ifs <;> ring
  have hP : ∀ a, ψ a * PowerSeries.constantCoeff (u a) =
      (if a ∈ T then ψ a * PowerSeries.constantCoeff (g a) else 0) -
      (if a ∈ T' then ψ a * PowerSeries.constantCoeff (g' a) else 0) := fun a => by
    simp only [u]; split_ifs <;> (try simp only [map_sub, map_zero]) <;> ring
  have hrep : Rep β r 0 (T ∪ T') u := by
    refine ⟨?_, fun a _ => ?_⟩
    · rw [Finset.sum_congr rfl fun a _ => hE a, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
        Finset.union_inter_cancel_left, Finset.union_inter_cancel_right, ← hR.1, ← hR'.1, sub_self]
    · simp only [u]
      refine conv_sub hr.le ?_ ?_
      · split_ifs with ha
        · exact hR.2 a ha
        · exact conv_zero
      · split_ifs with ha
        · exact conv_of_le_radius hr.le (le_max_left _ _) (hR'.2 a ha)
        · exact conv_zero
  have e2 := hz0 r hr0 _ _ hrep
  rw [Finset.sum_congr rfl fun a _ => hP a, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
    Finset.union_inter_cancel_left, Finset.union_inter_cancel_right, ← e1] at e2
  exact (sub_eq_zero.1 e2).symm

end
end AbsoluteGrothendieck.W72.TorsionTranslation
