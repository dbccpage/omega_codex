import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.LatticeMapEquality

namespace AbsoluteGrothendieck.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {CC CC1 : Type} [NontriviallyNormedField CC] [CharZero CC] [NontriviallyNormedField CC1] [CharZero CC1]
  {h h1 R R1 : ℕ} (γ : CC ≃+* CC1) {c : CC1} {β : (Fin h → ℤ_[p]) → CC} {β1 : (Fin h1 → ℤ_[p]) → CC1}
  {A : Matrix (Fin R1) (Fin R) (PowerSeries CC1)} {A' : Matrix (Fin R) (Fin R1) (PowerSeries CC1)}

theorem rank_comparison_final_step (q : (Fin h → ℤ_[p]) ≃ (Fin h1 → ℤ_[p])) (hγ : ∀ a, ‖γ a‖ = ‖a‖) (hc : ‖c‖ = 1)
    (hβ : ∀ a, β1 (q a) = c * γ (β a)) (hH : ∀ f g, Hol β1 f → Hol β1 g → Hol β1 (f + g) ∧ Hol β1 (f * g))
    (hA : ∀ i j, Hol β1 (A i j)) (hA' : ∀ i j, Hol β1 (A' i j)) (a1 : A * A' = 1) (a2 : A' * A = 1)
    {T T' : Matrix (Fin R) (Fin R) (PowerSeries CC)} {T1 : Matrix (Fin R1) (Fin R1) (PowerSeries CC1)}
    (hT : (A.map fun f => PowerSeries.X * PowerSeries.derivative (R := CC1) f) + T1 * A =
      A * T'.map (mapRescaleRingHom (γ : CC →+* CC1) c)) {δ : Fin R → Fin h → ℤ_[p]} {δ1 : Fin R1 → Fin h1 → ℤ_[p]}
    (hdd : ∀ r, ∑ r1, A r1 r * (es (β1 (δ1 r1)) - 1) = mapRescaleRingHom (γ : CC →+* CC1) c (es (β (δ r)) - 1)) {y : CC}
    (hsec : ∀ w : Fin R → PowerSeries CC, dd β δ w = 0 → ∀ i,
      ThetaConnection T' w i = ThetaConnection T w i + PowerSeries.C y * PowerSeries.X * w i) (x : CC)
    (K : Submodule CC (Fin R → PowerSeries CC)) (K1 : Submodule CC1 (Fin R1 → PowerSeries CC1))
    (hK : ∀ w, w ∈ K ↔ IsEig β T x w ∧ dd β δ w = 0)
    (hK1 : ∀ w, w ∈ K1 ↔ IsEig β1 T1 (c * γ (x + y)) w ∧ dd β1 δ1 w = 0) :
    Module.finrank CC1 K1 = Module.finrank CC K := by
  have hc0 : c ≠ 0 := fun e => by rw [e, norm_zero] at hc; exact zero_ne_one hc
  refine finrank_eq_of_semilinear_bijective γ (semilinearSectionMap (γ : CC →+* CC1) c A) (semilinearSectionMap_add _ c A) (semilinearSectionMap_smul _ c A) (semilinearSectionMap_bijective γ hc0 a1 a2) K K1
    fun w => ?_
  rw [hK, hK1, dd_sectionMap_eq_rescaleMap_dd _ c A hdd, map_eq_zero_iff _ (rescaleMap_injective _ c hc0)]
  refine and_congr_left fun hw => ?_
  unfold IsEig
  rw [← S_hol γ q hγ hc hβ hH hA hA' a2 w, ← semilinearSectionMap_eigensection γ hc0 a2 hT (x + y) w]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  rw [hsec w hw i, map_add]
  constructor <;> intro e <;> linear_combination e
end
