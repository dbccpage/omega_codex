import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenTransport.VectorEquivariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenEquivariance.Density
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.ActionProperties
namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariance
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules
  AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃ AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.SenSplittingMarkedGroup.O MvPowerSeries Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h h' R R' : ℕ}

theorem vec_gauss (σ0 : padicAbsGaloisGroup p) (M : Fin h → Fin h' → ℤ_[p]) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {v : Fin R → padicComplexPowerSeries p h} (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    (∀ i, semilinearPushforwardVec σ0 M v i ∈ tateAlgebraEqualRadius ℂ_[p] h' r) ∧
      vectorGaussNorm r (semilinearPushforwardVec σ0 M v) ≤ vectorGaussNorm r v :=
  ⟨fun i => (th_gauss σ0 M hr0 hr1 (hv i)).1, vectorGaussNorm_le_of_forall_le₂ (vectorGaussNorm_nonneg₂ _) fun i =>
    (th_gauss σ0 M hr0 hr1 (hv i)).2.trans (polyradiusGaussNorm_le_vectorGaussNorm₂ _ i)⟩

theorem vec_lin (σ0 : padicAbsGaloisGroup p) (M : Fin h → Fin h' → ℤ_[p]) (x : ℤ_[p])
    (a v w : Fin R → padicComplexPowerSeries p h) :
    semilinearPushforwardVec σ0 M (fun i => C ((rankOneBaseCp p).ι x)⁻¹ * (a i - v i) - w i) =
      fun i => C ((rankOneBaseCp p).ι x)⁻¹ * (semilinearPushforwardVec σ0 M a i - semilinearPushforwardVec σ0 M v i) - semilinearPushforwardVec σ0 M w i := by
  funext i
  simp only [semilinearPushforwardVec]
  rw [← semilinearPushforwardRingHom_apply, ← semilinearPushforwardRingHom_apply, ← semilinearPushforwardRingHom_apply, ← semilinearPushforwardRingHom_apply, map_sub, map_mul, map_sub,
    semilinearPushforwardRingHom_apply σ0 M (C _), semilinear_pushforward_C, padicAbsGalois_smul_def, map_inv₀, ← padicAbsGalois_smul_def, iota_fix]

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport
