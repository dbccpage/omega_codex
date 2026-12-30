import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.MultiplicationMatrices.MonomialMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.MultiplicationMatrices.MatrixOfSum
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.MultiplicationMatrices.SubstitutionCoefficients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.RadiiAndCharacters

namespace AbsoluteGrothendieck.W72.Mult
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

theorem norm_zc_le_one {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) : ‖GaussFieldAbelConverse.zc p x‖ ≤ 1 := by
  show ‖algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p])‖ ≤ 1
  rw [norm_algebraMap']
  exact PadicInt.norm_le_one x

theorem exists_admissibleRadius_inv_le_pow (p : ℕ) [Fact p.Prime] (q : ℕ) :
    ∃ R ∈ admissibleNormRadii ℂ_[p] p, 0 ≤ R ∧ R ≤ 1 ∧ (p : ℝ)⁻¹ ≤ R ^ q := by
  have ht : Tendsto (fun m => torsionPointRadius p m ^ q) atTop (𝓝 1) := by
    simpa using (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.tendsto_cyclotomicRadius_one p).pow q
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨m, hm⟩ := (ht.eventually (Ioi_mem_nhds hp1)).exists
  exact ⟨torsionPointRadius p m, AbsoluteGrothendieck.MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ m, (AbsoluteGrothendieck.SenDataFromTilt.J.torsionPointRadius_pos m).le,
    (AbsoluteGrothendieck.SenDataFromTilt.J.torsionPointRadius_lt_one m).le, le_of_lt hm⟩

section
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC] {p h : ℕ} [Fact p.Prime]

theorem norm_lin_sub_le_of_single {io : ℂ_[p] →+* CC} (hio : ∀ a, ‖io a‖ = ‖a‖) {β0 β1 : (Fin h → ℤ_[p]) → CC}
    (hL0 : Lin io β0) (hL1 : Lin io β1) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : ∀ i, ‖β1 (Pi.single i 1) - β0 (Pi.single i 1)‖ ≤ η) (a : Fin h → ℤ_[p]) :
    ‖β1 a - β0 a‖ ≤ η := by
  rw [hL1 a, hL0 a, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hη0 fun i _ => ?_
  rw [← mul_sub, norm_mul, hio]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_zc_le_one _)).trans (hη i)

theorem norm_le_norm_add_of_lt {x y : CC} (h : ‖y‖ < ‖x‖) : ‖x‖ ≤ ‖x + y‖ := by
  have := IsUltrametricDist.norm_add_le_max (x + y) (-y)
  rw [add_neg_cancel_right, norm_neg] at this
  exact (le_max_iff.1 this).resolve_right (not_le.2 h)
end

end
end AbsoluteGrothendieck.W72.Mult
