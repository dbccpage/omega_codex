import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxCalculus.Pushforward
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxCalculus.OperatorIntertwining

namespace AbsoluteGrothendieck.W72.Fox
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
  AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SenOperatorRankOne.Stmt
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem linearMap_pi_eq_sum_single {h h' : ℕ} (π : (Fin h' → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p])) (x : Fin h' → ℤ_[p]) :
    π x = ∑ k, x k • π (Pi.single k 1) := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← map_smul]
  congr 1
  funext j
  by_cases hj : j = k <;> simp [hj]

theorem foxDerivation_naturality {X : Ctx p} (M M' : Mod X) (π : M'.B →ₗ[ℤ_[p]] M.B) (hle : M'.V ≤ M.V)
    (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v)) {act : OpenInertiaAction p M.h} {U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)}
    (hFx : IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U)
    {act' : OpenInertiaAction p M'.h} {U' : padicInertiaSubgroup p → Matrix (Fin M'.R) (Fin M'.R) (padicIntMvPowerSeries p M'.h)}
    (hP' : Pair p X.ρ M'.V act' M'.ab)
    (hFx' : IsFoxDerivationMatrix (R := M'.R) (m := 0) p X.ρ M'.V M'.V act' M'.ab M'.b Fin.elim0 M'.D U')
    {y : X.F} (hy : y ∈ M'.V) (r : Fin M.R) :
    M.D y r = ∑ l, M.D (M'.b l) r * binomialSubstRingHom (fun i => π (Pi.single i 1)) (M'.D y l) := by
  have hπ' : ∀ v ∈ M'.V, M.ab v = ∑ k, M'.ab v k • (fun i => π (Pi.single i 1)) k :=
    fun v hv => by rw [hπ v hv, linearMap_pi_eq_sum_single]
  refine crossedMap_eq_sum_of_basis (E := fun y => M.D y r) M'.ex.2.1 hP'.2.2.1 _ hπ' (fun v hv w hw => ?_) (fun k => ?_)
    (D' := M'.D) (fun v hv w hw => hFx'.1 v hv w hw) (fun k l => hFx'.2.2.2.1 k l) (fun l => hFx'.2.1 l) hy
  · have e := congrFun (hFx.1 v (hle hv) w (hle hw)) r
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using e
  · have hc : Continuous fun y : M'.V => (⟨(y : X.F), hle y.2⟩ : M.V) :=
      continuous_subtype_val.subtype_mk _
    exact (hFx.2.2.2.1 k r).comp_continuous hc

end
end AbsoluteGrothendieck.W72.Fox
