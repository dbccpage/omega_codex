import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.BoundedQuotient
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.Statements

namespace AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime
open AbsoluteGrothendieck.OpenSubgroupModule.Sen
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology
open AbsoluteGrothendieck.L0 (form chi)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ}
variable {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}

theorem senOperator_gaussNorm_bound (hS : SenAtEveryPrime p act N U T) (k : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ v ∈ convergentVectors p h R (torsionPointRadius p k),
    SenOperatorOnVectors p N T v ∈ convergentVectors p h R (torsionPointRadius p k) ∧
      vectorGaussNorm (torsionPointRadius p k) (SenOperatorOnVectors p N T v) ≤ D * vectorGaussNorm (torsionPointRadius p k) v := by
  obtain ⟨hr0, hr1⟩ := radius_pos_and_lt_one (p := p) k
  obtain ⟨B, hB0, hB⟩ := SenEquivariance.eq_bd hr0 (-T) fun i j => neg_mem (hS.2.2.1 _ (AbsoluteGrothendieck.MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ k) i j)
  obtain ⟨D, hD⟩ := exists_gaussNorm_eulerDerivation_le N hr0 hr1
  refine ⟨|D| + B, by positivity, fun v hv => ?_⟩
  have hv' : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) := hv
  have e : ∀ i, SenOperatorOnVectors p N T v i = LogarithmicVectorField p N (v i) - (-T).mulVec v i := fun i => by
    rw [Matrix.neg_mulVec, Pi.neg_apply, sub_neg_eq_add, SenOperatorOnVectors]
  have h0 := vectorGaussNorm_nonneg₂ (r := torsionPointRadius p k) v
  have hE := fun i => eulerDerivation_mem_tateAlgebra N hr0 hr1 (hv' i)
  refine ⟨fun i => ?_, vectorGaussNorm_le_of_forall_le₂ (by positivity) fun i => ?_⟩
  · rw [e]
    exact sub_mem (hE i) ((hB v hv').1 i)
  · rw [e]
    have h1 := hD _ (hv' i)
    have h2 := (polyradiusGaussNorm_le_vectorGaussNorm₂ _ i).trans (hB v hv').2
    have h3 := polyradiusGaussNorm_le_vectorGaussNorm₂ (r := torsionPointRadius p k) v i
    have h4 := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg (fun _ : Fin h => torsionPointRadius p k) (v i)
    refine (der_gauss_sub hr0 (hE i) ((hB v hv').1 i)).trans (max_le ?_ ?_) <;>
      nlinarith [le_abs_self D, abs_nonneg D]

def senOperatorConvergent (hS : SenAtEveryPrime p act N U T) (k : ℕ) : convergentVectors p h R (torsionPointRadius p k) →ₗ[ℂ_[p]] convergentVectors p h R (torsionPointRadius p k) where
  toFun v := ⟨SenOperatorOnVectors p N T v, ((senOperator_gaussNorm_bound hS k).choose_spec.2 v v.2).1⟩
  map_add' v w := Subtype.ext (funext fun i => by
    simp only [SenOperatorOnVectors, Submodule.coe_add, Pi.add_apply, eulerDerivation_add, Matrix.mulVec_add]
    ring)
  map_smul' a v := Subtype.ext (funext fun i => by
    simp only [SenOperatorOnVectors, Submodule.coe_smul, Matrix.mulVec_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_C_mul,
      eulerDerivation_C_mul, mul_add])

end

end AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime
