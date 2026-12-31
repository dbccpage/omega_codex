import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Transport.DifferentiableVectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Transport.ThetaDerivative

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Tr
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn MvPowerSeries Filter Topology
open AbsoluteGrothendieck.OpenSubgroupModule.Sec (hasCyclotomicDeriv sc_l sc_q sc_l_mem sc_l_eq cyclotomicDeriv_inertia_orbit_eq_zero_atEveryPrime hasCyclotomicDeriv_map hasCyclotomicDeriv_congr sc_z0 sc_jet_eq)
open AbsoluteGrothendieck.OpenSubgroupModule.Sen (convergentVectors actionConvergent jetLinearMap jetL_bd jet_lim lin_vec act_vector_sub_sum)
open AbsoluteGrothendieck.ClosedSurfaceClasses (IsFreeSenModule)
open scoped MvPowerSeries.WithPiTopology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e R : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))}
  {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))}
  {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}

theorem senOperator_sub_mem_of_hasCyclotomicDeriv_atEveryPrime (hp3 : 2 ≤ p) (hB : IsFreeSenModule p d e R act c up U T) (hL : isLogHodgeTateDecomposition p d e c up t u) (k : ℕ)
    {K : Subgroup (padicInertiaSubgroup p)} (hK : IsOpen (K : Set (padicInertiaSubgroup p)))
    (Z : Submodule (padicComplexPowerSeries p (d + 1 + e)) (Fin R → padicComplexPowerSeries p (d + 1 + e)))
    (hk : ∀ x, (∀ r, mvSeriesVanishesToOrder k (x r)) → x ∈ Z) (hρ : ∀ σ ∈ K, ∀ x ∈ Z, semilinearVectorAction₂ p act U σ x ∈ Z)
    {a : padicInertiaSubgroup p → Fin R → padicComplexPowerSeries p (d + 1 + e)} {v w : Fin R → padicComplexPowerSeries p (d + 1 + e)} (ha : hasCyclotomicDeriv a v w)
    (hv : ∀ σ ∈ K, semilinearVectorAction₂ p act U σ v - a σ ∈ Z) : senThetaOperator c t T v - w ∈ Z := by
  let J : (Fin R → padicComplexPowerSeries p (d + 1 + e)) →ₗ[ℂ_[p]] (Fin R × multiIndexDegLe (d + 1 + e) k → ℂ_[p]) :=
    LinearMap.pi fun rK => (coeff rK.2.1).comp (LinearMap.proj rK.1)
  have hJc : Continuous J := continuous_pi fun rK =>
    (WithPiTopology.continuous_coeff ℂ_[p] rK.2.1).comp (continuous_apply rK.1)
  obtain ⟨n, L, hLQ⟩ := tr_quot ((Z.restrictScalars ℂ_[p]).map J)
  have hπ : ∀ y, (L.comp J) y = 0 ↔ y ∈ Z := fun y => by
    rw [LinearMap.comp_apply, hLQ]
    refine ⟨fun ⟨z, hz, e⟩ => ?_, fun hy => ⟨y, hy, rfl⟩⟩
    have := Z.add_mem (hk (y - z) fun r I hI => by
      have h1 : coeff I (z r) = coeff I (y r) := congrFun e (r, ⟨I, mem_multiIndicesDegreeLe_iff.2 hI⟩)
      rw [Pi.sub_apply, map_sub, h1, sub_self]) hz
    rwa [sub_add_cancel] at this
  have hc : Continuous (L.comp J) := L.continuous_of_finiteDimensional.comp hJc
  generalize L.comp J = π at hπ hc
  have hπ' : ∀ y z, π y = π z ↔ y - z ∈ Z := fun y z => by rw [← hπ, map_sub, sub_eq_zero]
  rw [← hπ']
  refine map_theta_eq_of_hasCyclotomicDeriv_atEveryPrime hp3 π (semilinearVectorAction₂ p act U) _ hK (fun σ κ _ c v u => act_vector_sub_sum σ c v u)
    (fun σ hσ v hv => (hπ _).2 (hρ σ hσ v ((hπ v).1 hv))) (tr_D act U (senThetaOperator c t T))
    (fun u hu => hasCyclotomicDeriv_map π hc hu) (fun x => ?_) v w
    (hasCyclotomicDeriv_congr hK (fun σ hσ => ((hπ' _ _).2 (hv σ hσ)).symm) (hasCyclotomicDeriv_map π hc ha))
  obtain ⟨s, hs, hZ⟩ := tr_D_span hB hL k x
  refine ⟨s, hs, (hπ' _ _).2 (hk _ hZ), (hπ' _ _).2 (hk _ fun r => ?_)⟩
  rw [← map_sub]
  exact mvSeriesVanishesToOrder_add k _ _ (mvSeriesVanishesToOrder_senDerivation hB.1 hL k _ (hZ r)) (Z_mulVec k T (x - s) hZ r)

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Tr
