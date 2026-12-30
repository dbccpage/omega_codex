import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.CoefficientRescaling

namespace AbsoluteGrothendieck.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {CC CC1 : Type} [NontriviallyNormedField CC] [CharZero CC] [NontriviallyNormedField CC1] [CharZero CC1]
  {h h1 R R1 : ℕ}

theorem hol_zero_series₂ (β : (Fin h → ℤ_[p]) → CC) : Hol β 0 := fun _ _ => ⟨∅, fun _ => 0, by simp, by simp⟩

theorem hol_mulVec {β : (Fin h → ℤ_[p]) → CC} (hH : ∀ f g, Hol β f → Hol β g → Hol β (f + g) ∧ Hol β (f * g))
    {A : Matrix (Fin R1) (Fin R) (PowerSeries CC)} (hA : ∀ i j, Hol β (A i j)) {v : Fin R → PowerSeries CC}
    (hv : ∀ j, Hol β (v j)) (i : Fin R1) : Hol β (A.mulVec v i) := by
  show Hol β (∑ j, A i j * v j)
  exact Finset.sum_induction (fun j => A i j * v j) (Hol β) (fun a b ha hb => (hH a b ha hb).1) (hol_zero_series₂ β)
    fun j _ => (hH _ _ (hA i j) (hv j)).2

def semilinearSectionMap (γ : CC →+* CC1) (c : CC1) (A : Matrix (Fin R1) (Fin R) (PowerSeries CC1)) (w : Fin R → PowerSeries CC) :
    Fin R1 → PowerSeries CC1 := A.mulVec fun r => mapRescaleRingHom γ c (w r)

theorem dd_sectionMap_eq_rescaleMap_dd (γ : CC →+* CC1) (c : CC1) (A : Matrix (Fin R1) (Fin R) (PowerSeries CC1))
    {β : (Fin h → ℤ_[p]) → CC} {β1 : (Fin h1 → ℤ_[p]) → CC1} {δ : Fin R → Fin h → ℤ_[p]}
    {δ1 : Fin R1 → Fin h1 → ℤ_[p]}
    (hdd : ∀ r, ∑ r1, A r1 r * (es (β1 (δ1 r1)) - 1) = mapRescaleRingHom γ c (es (β (δ r)) - 1)) (w : Fin R → PowerSeries CC) :
    dd β1 δ1 (semilinearSectionMap γ c A w) = mapRescaleRingHom γ c (dd β δ w) := by
  simp only [dd, semilinearSectionMap, Matrix.mulVec, dotProduct, map_sum, map_mul, ← hdd, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem semilinearSectionMap_add (γ : CC →+* CC1) (c : CC1) (A : Matrix (Fin R1) (Fin R) (PowerSeries CC1))
    (v w : Fin R → PowerSeries CC) : semilinearSectionMap γ c A (v + w) = semilinearSectionMap γ c A v + semilinearSectionMap γ c A w := by
  unfold semilinearSectionMap
  rw [← Matrix.mulVec_add]
  congr 1
  funext r
  exact map_add _ _ _

theorem semilinearSectionMap_series_smul (γ : CC →+* CC1) (c : CC1) (A : Matrix (Fin R1) (Fin R) (PowerSeries CC1))
    (f : PowerSeries CC) (w : Fin R → PowerSeries CC) : semilinearSectionMap γ c A (f • w) = mapRescaleRingHom γ c f • semilinearSectionMap γ c A w := by
  unfold semilinearSectionMap
  rw [← Matrix.mulVec_smul]
  congr 1
  funext r
  exact map_mul _ _ _

theorem semilinearSectionMap_smul (γ : CC →+* CC1) (c : CC1) (A : Matrix (Fin R1) (Fin R) (PowerSeries CC1))
    (a : CC) (w : Fin R → PowerSeries CC) : semilinearSectionMap γ c A (a • w) = γ a • semilinearSectionMap γ c A w := by
  have e : a • w = (PowerSeries.C a : PowerSeries CC) • w := by
    funext r; simp only [Pi.smul_apply, smul_eq_mul, PowerSeries.smul_eq_C_mul]
  rw [e, semilinearSectionMap_series_smul, rescaleMap_C]
  funext r; simp only [Pi.smul_apply, smul_eq_mul, PowerSeries.smul_eq_C_mul]

theorem semilinearSectionMap_injective (γ : CC →+* CC1) {c : CC1} (hc : c ≠ 0) {A : Matrix (Fin R1) (Fin R) (PowerSeries CC1)}
    {A' : Matrix (Fin R) (Fin R1) (PowerSeries CC1)} (hA : A' * A = 1) : Function.Injective (semilinearSectionMap γ c A) := by
  intro v w e
  have := congrArg A'.mulVec e
  simp only [semilinearSectionMap, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec] at this
  exact funext fun r => rescaleMap_injective γ c hc (congrFun this r)

theorem Th_mulVec_of_intertwines {A : Matrix (Fin R1) (Fin R) (PowerSeries CC1)} {T1 : Matrix (Fin R1) (Fin R1) (PowerSeries CC1)}
    {T2 : Matrix (Fin R) (Fin R) (PowerSeries CC1)}
    (hA : (A.map fun f => PowerSeries.X * PowerSeries.derivative (R := CC1) f) + T1 * A = A * T2)
    (v : Fin R → PowerSeries CC1) : ThetaConnection T1 (A.mulVec v) = A.mulVec (ThetaConnection T2 v) := by
  have e : ThetaConnection T2 v = (fun i => PowerSeries.X * PowerSeries.derivative (R := CC1) (v i)) + T2.mulVec v := rfl
  rw [e, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← hA, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
  funext i
  simp only [ThetaConnection, Pi.add_apply, ← add_assoc]
  congr 1
  simp only [Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Matrix.map_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
end
