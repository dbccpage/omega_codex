import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.EigensectionsModuloSubmodule.TorsionPointJets

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.EigensectionsModuloSubmodule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne
  AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R m q : ℕ}
  {β : (Fin h → ℤ_[p]) → CC} {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {xs : Fin R → CC}
  {ws : Fin R → Fin R → PowerSeries CC}
  {E : Matrix (Fin R) (Fin m) (PowerSeries CC)} {W : Matrix (Fin R) (Fin q) (PowerSeries CC)}
  {La : Matrix (Fin m) (Fin R) (PowerSeries CC)} {La' : Matrix (Fin q) (Fin R) (PowerSeries CC)}
  {g : PowerSeries CC} {Γ : Matrix (Fin m) (Fin m) (PowerSeries CC)}
local notation "s" => (PowerSeries.X : PowerSeries CC)
local notation "∂" => PowerSeries.derivative (R := CC)

theorem sc_coordD {x : CC} {c : Fin R → CC} {w : Fin R → PowerSeries CC}
    (h9 : w = ∑ i, (PowerSeries.C (c i) * es (x - xs i)) • ws i) (r : Fin R) :
    w r = ∑ i, PowerSeries.C (c i) * es (x - xs i) * ws i r ∧ ∂ (w r) - PowerSeries.C x * w r =
      ∑ i, PowerSeries.C (c i) * es (x - xs i) * (∂ (ws i r) - PowerSeries.C (xs i) * ws i r) := by
  rw [h9]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, Finset.mul_sum, Derivation.leibniz,
    derivative_expSeries_eq, PowerSeries.derivative_C, map_sub, ← Finset.sum_sub_distrib]
  exact ⟨trivial, Finset.sum_congr rfl fun i _ => by ring⟩

theorem sc_rank (H : holomorphicClosureProperties₂ β) (hB : EigBasis p β T xs ws) (hS : IsSubconnectionModEigensections p β T E W La La' g Γ)
    (ψ : AddChar (Fin h → ℤ_[p]) CC) (hψ : Tors β ψ) (V : torsionValueProperties β (val β ψ)) (hg : val β ψ g ≠ 0)
    {x : CC} {w : Fin R → PowerSeries CC} (hw : IsEigensectionInSpan p β T E W La La' g x w)
    (h0 : ∀ j, val β ψ (∂ (La.mulVec w j)) = 0) : La.mulVec w = 0 := by
  classical
  obtain ⟨a, ha⟩ := Classical.axiomOfChoice hS.2.2.2.2.2.2.1
  obtain ⟨t, ht⟩ := sc_jet H V hB.1.1 hS hg ha hw h0
  obtain ⟨c, hc, hcw⟩ := sc_coord H hB hw.1
  choose d hd hdW using fun j => sc_coord H hB (ha j)
  let e : Fin R → PowerSeries CC := fun i => PowerSeries.C (c i) * es (x - xs i) -
    ∑ j, PowerSeries.C (t j) * (PowerSeries.C (d j i) * es (a j - xs i))
  have heH : ∀ i, Hol β (e i) := fun i =>
    hol_sub_of_closure H (hol_C_mul_exp H (hc i)) (hol_sum_of_closure H _ fun j => H.mul (H.C _) (hol_C_mul_exp H (hd j i)))
  have hws := fun i => (hB.1.2.2.1 i).1
  have hD : ∀ i r, Hol β (∂ (ws i r) - PowerSeries.C (xs i) * ws i r) :=
    fun i r => hol_sub_of_closure H (H.der (hws i r)) (H.mul (H.C _) (hws i r))
  have he : ∀ z : Fin R → PowerSeries CC, (∀ i, Hol β (z i)) → ∑ i, val β ψ (e i) * val β ψ (z i) =
      val β ψ (∑ i, PowerSeries.C (c i) * es (x - xs i) * z i -
        ∑ j, PowerSeries.C (t j) * ∑ i, PowerSeries.C (d j i) * es (a j - xs i) * z i) := fun z hz => by
    simp only [← fun i => V.mul (heH i) (hz i)]
    rw [← torsionValue_sum H V _ fun i => H.mul (heH i) (hz i)]
    congr 1
    simp only [e, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  have hla := hB.2.2.2.1 ψ hψ (fun i => val β ψ (e i)) (fun r => by
    rw [he _ fun i => hws i r, ← (sc_coordD hcw r).1]
    simp only [← fun j => (sc_coordD (hdW j) r).1]
    exact (ht r).1) (fun r => by
    rw [he _ fun i => hD i r, ← (sc_coordD hcw r).2]
    simp only [← fun j => (sc_coordD (hdW j) r).2]
    exact (ht r).2)
  have hv : ∀ {c y : CC}, (c ≠ 0 → Hol β (es y)) →
      val β ψ (PowerSeries.C c * es y) = c * val β ψ (es y) := fun {c y} hc => by
    by_cases h1 : c = 0
    · simpa [h1] using V.C 0
    · rw [V.mul (H.C _) (hc h1), V.C]
  let t' : Fin q → CC := fun j => if Hol β (es (x - a j)) then t j / val β ψ (es (x - a j)) else 0
  have hcd : ∀ i, c i = ∑ j, t' j * d j i := fun i => by
    by_cases hi : Hol β (es (x - xs i))
    · have h1 := congrFun hla i
      simp only [e, Pi.zero_apply] at h1
      rw [torsionValue_sub H V (hol_C_mul_exp H (hc i)) (hol_sum_of_closure H _ fun j => H.mul (H.C _) (hol_C_mul_exp H (hd j i))),
        torsionValue_sum H V _ fun j => H.mul (H.C _) (hol_C_mul_exp H (hd j i)), hv (hc i), sub_eq_zero] at h1
      apply mul_right_cancel₀ (value_exp_ne_zero H V hi)
      rw [h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [V.mul (H.C _) (hol_C_mul_exp H (hd j i)), V.C, hv (hd j i)]
      by_cases h2 : d j i = 0
      · simp [h2]
      · have h3 := hol_exp_sub H hi (hd j i h2)
        rw [show x - xs i - (a j - xs i) = x - a j by ring] at h3
        have h4 := value_exp_ne_zero H V h3
        rw [show x - xs i = x - a j + (a j - xs i) by ring, expSeries_add₅, V.mul h3 (hd j i h2)]
        simp only [t', if_pos h3]
        field_simp
    · rw [not_not.1 (mt (hc i) hi)]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      by_cases h2 : d j i = 0
      · simp [h2]
      · refine mul_eq_zero_of_left (if_neg fun h4 => hi ?_) _
        have := hol_exp_add H h4 (hd j i h2)
        rwa [show x - a j + (a j - xs i) = x - xs i by ring] at this
  have hW : w = W.mulVec fun j => PowerSeries.C (t' j) * es (x - a j) := by
    rw [sc_mv, hcw]
    simp only [hdW, Finset.smul_sum, smul_smul, hcd, map_sum, Finset.sum_mul, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [show x - xs i = x - a j + (a j - xs i) by ring, expSeries_add₅, map_mul]
    congr 1
    ring
  rw [hW, Matrix.mulVec_mulVec, hS.1.2.2.1, Matrix.zero_mulVec]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.EigensectionsModuloSubmodule
