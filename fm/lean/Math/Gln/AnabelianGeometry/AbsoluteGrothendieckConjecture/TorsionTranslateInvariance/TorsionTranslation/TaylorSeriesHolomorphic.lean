import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslation.ValueAtTorsionPoint

namespace AbsoluteGrothendieck.W72.TorsionTranslation
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC] {p : ℕ} [Fact p.Prime]
  {h : ℕ}

theorem iter_hol {β : (Fin h → ℤ_[p]) → CC} (hD : ∀ F, Hol β F → Hol β (PowerSeries.derivative (R := CC) F))
    {f : PowerSeries CC} (hf : Hol β f) (n : ℕ) : Hol β ((PowerSeries.derivative (R := CC))^[n] f) := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact hD _ ih

theorem rep_valueTaylorSeries {β : (Fin h → ℤ_[p]) → CC} {ψ : AddChar (Fin h → ℤ_[p]) CC} {r0 : ℝ}
    (hz0 : ∀ r, r0 ≤ r → ∀ T g, Rep β r 0 T g → ∑ a ∈ T, ψ a * PowerSeries.constantCoeff (g a) = 0)
    (hval : ∀ F, Hol β F → ValAt β ψ F (val β ψ F))
    (hD : ∀ F, Hol β F → Hol β (PowerSeries.derivative (R := CC) F))
    {f : PowerSeries CC} (hf : Hol β f) {r : ℝ} (hr0 : r0 ≤ r) (hr : 0 < r)
    {T : Finset (Fin h → ℤ_[p])} {g : (Fin h → ℤ_[p]) → PowerSeries CC} (hR : Rep β r f T g) :
    tuG (val β ψ) f = ∑ a ∈ T, es (β a) * (PowerSeries.C (ψ a) * g a) := by
  ext n
  rw [coeff_valueTaylorSeries, map_sum]
  have hHn := iter_hol hD hf n
  have hRn : Rep β r ((PowerSeries.derivative (R := CC))^[n] f) T (fun a => tbH (β a) n (g a)) :=
    ⟨by rw [hR.1, iterate_derivative_sum_es_mul], fun a ha => conv_twistedIteratedDeriv hr _ n (hR.2 a ha)⟩
  rw [val_eq_sum_of_rep hz0 hHn (hval _ hHn) hr0 hr hRn, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_left_comm, PowerSeries.coeff_C_mul, coeff_es_mul_eq_constantCoeff_div_factorial, mul_div_assoc]

theorem hol_valueTaylorSeries {β : (Fin h → ℤ_[p]) → CC} {ψ : AddChar (Fin h → ℤ_[p]) CC} {r0 : ℝ}
    (hz0 : ∀ r, r0 ≤ r → ∀ T g, Rep β r 0 T g → ∑ a ∈ T, ψ a * PowerSeries.constantCoeff (g a) = 0)
    (hval : ∀ F, Hol β F → ValAt β ψ F (val β ψ F))
    (hD : ∀ F, Hol β F → Hol β (PowerSeries.derivative (R := CC) F))
    {f : PowerSeries CC} (hf : Hol β f) : Hol β (tuG (val β ψ) f) := by
  intro r hr
  have hr' : 0 < max r r0 := lt_of_lt_of_le hr (le_max_left _ _)
  obtain ⟨T, g, hR⟩ := hf (max r r0) hr'
  exact ⟨T, fun a => PowerSeries.C (ψ a) * g a, rep_valueTaylorSeries hz0 hval hD hf (le_max_right _ _) hr' hR,
    fun a ha => conv_of_le_radius hr.le (le_max_left _ _) (conv_mul hr'.le (conv_C _) (hR.2 a ha))⟩

end
end AbsoluteGrothendieck.W72.TorsionTranslation
