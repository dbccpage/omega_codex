import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.SplittingComparison.ExponentialBasisMatrix

namespace AbsoluteGrothendieck.W72.U
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC] {h R : ℕ}

theorem lin_zero_eq_zero {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC} (hβ : Lin io β) : β 0 = 0 := by
  rw [hβ 0]; simp

theorem lin_map_neg {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC} (hβ : Lin io β) (a : Fin h → ℤ_[p]) :
    β (-a) = -β a := by
  rw [hβ (-a), hβ a, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

theorem holomorphicSubring_hol_es {β : (Fin h → ℤ_[p]) → CC} (a : Fin h → ℤ_[p]) : Hol β (es (β a)) := fun r _ =>
  ⟨{a}, fun _ => 1, by simp, fun _ _ => conv_one⟩

theorem hol_C {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC} (hβ : Lin io β) (c : CC) :
    Hol β (PowerSeries.C c) := fun r _ =>
  ⟨{0}, fun _ => PowerSeries.C c, by simp [lin_zero_eq_zero hβ, expSeries_zero₅], fun _ _ => conv_C c⟩

theorem hol_add_mul_derivative (hF : FunAuxiliaryStatement p) {io : ℂ_[p] →+* CC} (hio : ∀ a, ‖io a‖ = ‖a‖) {β : (Fin h → ℤ_[p]) → CC}
    (hβ : Lin io β) {f g : PowerSeries CC} (hf : Hol β f) (hg : Hol β g) :
    Hol β (f + g) ∧ Hol β (f * g) ∧ Hol β (PowerSeries.derivative (R := CC) f) := by
  have H := (hF CC io h β hio hβ).1
  exact ⟨fun r hr => (H r hr f g (hf r hr) (hg r hr)).1, fun r hr => (H r hr f g (hf r hr) (hg r hr)).2.1,
    fun r hr => (H r hr f g (hf r hr) (hg r hr)).2.2.1⟩

def holSeriesSubring (hF : FunAuxiliaryStatement p) {io : ℂ_[p] →+* CC} (hio : ∀ a, ‖io a‖ = ‖a‖) {β : (Fin h → ℤ_[p]) → CC}
    (hβ : Lin io β) : Subring (PowerSeries CC) where
  carrier := {f | Hol β f}
  add_mem' hf hg := (hol_add_mul_derivative hF hio hβ hf hg).1
  mul_mem' hf hg := (hol_add_mul_derivative hF hio hβ hf hg).2.1
  zero_mem' := by simpa using hol_C hβ (0 : CC)
  one_mem' := by simpa using hol_C hβ (1 : CC)
  neg_mem' {f} hf := by
    have := (hol_add_mul_derivative hF hio hβ (hol_C hβ (-1 : CC)) hf).2.1
    simpa using this

theorem mem_holSeriesSubring (hF : FunAuxiliaryStatement p) {io : ℂ_[p] →+* CC} (hio : ∀ a, ‖io a‖ = ‖a‖) {β : (Fin h → ℤ_[p]) → CC}
    (hβ : Lin io β) {f : PowerSeries CC} : f ∈ holSeriesSubring hF hio hβ ↔ Hol β f := Iff.rfl

theorem isEig_exp_smul (hF : FunAuxiliaryStatement p) {io : ℂ_[p] →+* CC} (hio : ∀ a, ‖io a‖ = ‖a‖) {β : (Fin h → ℤ_[p]) → CC}
    (hβ : Lin io β) {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {x : CC} {v : Fin R → PowerSeries CC}
    (hv : IsEig β T x v) (a : Fin h → ℤ_[p]) : IsEig β T (x + β a) (es (β a) • v) := by
  refine ⟨fun i => (hol_add_mul_derivative hF hio hβ (holomorphicSubring_hol_es a) (hv.1 i)).2.1, fun i => ?_⟩
  have e := hv.2 i
  simp only [ThetaConnection] at e ⊢
  rw [Matrix.mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul, Derivation.leibniz, AbsoluteGrothendieck.W72.SplittingComparison.exponentialBasis_derivative_es, map_add]
  linear_combination es (β a) * e

end
end AbsoluteGrothendieck.W72.U
