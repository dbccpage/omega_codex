import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.EigensectionSubspace.HolomorphicVectors

namespace AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne.S0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R m : ℕ}
  {β : (Fin h → ℤ_[p]) → CC} {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {xs : Fin R → CC}
  {ws : Fin R → Fin R → PowerSeries CC}
local notation "s" => (PowerSeries.X : PowerSeries CC)
local notation "∂" => PowerSeries.derivative (R := CC)

theorem Th_comb (hB : EigBasis p β T xs ws) (f : Fin R → PowerSeries CC) :
    ThetaConnection T (∑ i, f i • ws i) = ∑ i, (s * ∂ (f i) + (1 + PowerSeries.C (xs i) * s) * f i) • ws i := by
  rw [Th_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Th_smul_leibniz]
  funext r
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, (hB.1.2.2.1 i).2 r]
  ring

theorem eigensection_key (H : holomorphicClosureProperties₂ β) (hB : EigBasis p β T xs ws) (x : CC) (Y : Fin R → PowerSeries CC) (G : PowerSeries CC)
    (hY : ∀ i, Hol β (Y i)) (hG : Hol β G) (hG0 : G ≠ 0)
    (he : G • ThetaConnection T Y - (s * ∂ G) • Y = ((1 + PowerSeries.C x * s) * G) • Y) :
    ∃ c : Fin R → CC, (∀ i, c i ≠ 0 → Eqv β 0 (x - xs i)) ∧
      IsEig β T x (∑ i, (PowerSeries.C (c i) * es (x - xs i)) • ws i) ∧
      Y = G • ∑ i, (PowerSeries.C (c i) * es (x - xs i)) • ws i := by
  obtain ⟨f, hf, hfe⟩ := exists_hol_coeff_X_smul_eq_sum H hB Y hY
  have hs : s ≠ 0 := PowerSeries.X_ne_zero
  have h1 : (s * G) • ThetaConnection T (s • Y) - (s * ∂ (s * G)) • (s • Y) = ((1 + PowerSeries.C x * s) * (s * G)) • (s • Y) := by
    funext r
    have := congrFun he r
    simp only [Th_smul_leibniz, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz,
      PowerSeries.derivative_X] at this ⊢
    linear_combination s * s * this
  rw [hfe, Th_comb hB] at h1
  simp only [Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib, ← sub_smul] at h1
  have h2 := eigBasis_coeff_unique hB _ _ h1
  have h3 : ∀ i, ∃ c : CC, f i = PowerSeries.C c * es (x - xs i) * (s * G) := fun i => by
    apply H.ode _ _ _ (mul_ne_zero hs hG0)
    apply mul_left_cancel₀ hs
    have := congrFun h2 i
    simp only [map_sub] at this ⊢
    linear_combination this
  choose c hc using h3
  have h4 : ∀ i, c i ≠ 0 → Eqv β 0 (x - xs i) := fun i hi => by
    apply H.eqv _ _ (mul_ne_zero hs hG0) (H.mul H.X hG)
    have := H.mul (H.C (c i)⁻¹) (hf i)
    rwa [hc, mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hi, map_one, one_mul] at this
  refine ⟨c, h4, ⟨fun r => ?_, fun r => ?_⟩, ?_⟩
  · rw [Finset.sum_apply]
    refine hol_sum_of_closure H _ fun i => H.mul ?_ ((hB.1.2.2.1 i).1 r)
    by_cases hi : c i = 0
    · simpa [hi] using hol_zero_of_closure H
    · obtain ⟨a, ha⟩ := h4 i hi
      rw [ha, zero_add]
      exact H.mul (H.C _) (H.es a)
  · rw [Th_comb hB]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Derivation.leibniz, derivative_expSeries_eq,
      PowerSeries.derivative_C, map_sub]
    exact Finset.sum_congr rfl fun i _ => by ring
  · funext r
    apply mul_left_cancel₀ hs
    have := congrFun hfe r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, hc] at this ⊢
    rw [this]
    exact Finset.sum_congr rfl fun i _ => by ring

variable {E : Matrix (Fin R) (Fin m) (PowerSeries CC)} {La : Matrix (Fin m) (Fin R) (PowerSeries CC)}
  {g : PowerSeries CC} {Γ : Matrix (Fin m) (Fin m) (PowerSeries CC)}

theorem smul_eq_mulVec_of_saturated (hS : Sub p β T E La g Γ) {g' : PowerSeries CC} (hg' : g' ≠ 0) {v : Fin R → PowerSeries CC}
    {f : Fin m → PowerSeries CC} (hv : g' • v = E.mulVec f) : g • v = E.mulVec (La.mulVec v) := by
  have h1 : g' • La.mulVec v = g • f := by
    rw [← Matrix.mulVec_smul, hv, Matrix.mulVec_mulVec, hS.2.2.2.2.2.1, Matrix.smul_mulVec, Matrix.one_mulVec]
  apply smul_right_injective _ hg'
  show g' • g • v = g' • E.mulVec (La.mulVec v)
  rw [← Matrix.mulVec_smul, h1, smul_comm, hv, Matrix.mulVec_smul]

theorem smul_Th_mulVec_eq (hS : Sub p β T E La g Γ) (f : Fin m → PowerSeries CC) :
    g • ThetaConnection T (E.mulVec f) = E.mulVec ((g * s) • (fun j => ∂ (f j)) + s • Γ.mulVec f) := by
  have h1 : E.mulVec f = ∑ j, f j • fun r => E r j := by
    funext r
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [h1, Th_finset_sum, Finset.smul_sum, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec]
  funext r
  have h2 := fun j => congrFun (hS.2.2.2.2.2.2 j) r
  simp only [Th_smul_leibniz, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Finset.mul_sum, ← Finset.sum_add_distrib] at h2 ⊢
  exact Finset.sum_congr rfl fun j _ => by linear_combination f j * h2 j

theorem smul_Th_eq_mulVec_mulVec (hS : Sub p β T E La g Γ) {v : Fin R → PowerSeries CC} (hv : g • v = E.mulVec (La.mulVec v)) :
    g • ThetaConnection T v = E.mulVec (La.mulVec (ThetaConnection T v)) := by
  have h1 := smul_Th_mulVec_eq hS (La.mulVec v)
  rw [← hv, Th_smul_leibniz, smul_add, smul_comm g _ v, hv, ← Matrix.mulVec_smul, ← eq_sub_iff_add_eq',
    ← Matrix.mulVec_sub, smul_smul] at h1
  exact smul_eq_mulVec_of_saturated hS (mul_ne_zero hS.1 hS.1) h1

end
end AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace
