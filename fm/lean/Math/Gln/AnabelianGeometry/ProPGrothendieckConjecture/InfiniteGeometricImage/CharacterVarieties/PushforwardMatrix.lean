import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CharacterVarieties.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.PowerSeriesFactorial.UniqueFactorisation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.PowerSeriesFactorial.PrimeP
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.LevelRaising.Pushforward

noncomputable section
namespace ProPGrothendieck.CharacterVariety
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open AbsoluteGrothendieck.SurfaceGroupFreeCover (up_push up_push_th up_push_cont up_ext)
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {h : ℕ}
def pushforwardMatrix (g : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p])) : Matrix (Fin h) (Fin h) ℤ_[p] := (LinearMap.toMatrix' g).transpose
theorem pushforward_matrix_th (g : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p])) (a : Fin h → ℤ_[p]) : up_push p (pushforwardMatrix g) (th p a) = th p (g a) := by
  rw [up_push_th, pushforwardMatrix, Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]
theorem pushforward_comp_eq_id_of_rightInverse (g g' : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p])) (e : ∀ a, g (g' a) = a) : (up_push p (pushforwardMatrix g)).comp (up_push p (pushforwardMatrix g')) = RingHom.id _ :=
  up_ext p _ _ ((up_push_cont p _).comp (up_push_cont p _)) continuous_id fun a => by simp [pushforward_matrix_th, e]
def pushforwardRingEquiv (g : (Fin h → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin h → ℤ_[p])) : padicIntMvPowerSeries p h ≃+* padicIntMvPowerSeries p h :=
  RingEquiv.ofRingHom (up_push p (pushforwardMatrix g.toLinearMap)) (up_push p (pushforwardMatrix g.symm.toLinearMap)) (pushforward_comp_eq_id_of_rightInverse _ _ g.apply_symm_apply) (pushforward_comp_eq_id_of_rightInverse _ _ g.symm_apply_apply)
theorem continuous_pushforwardRingEquiv (g : (Fin h → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin h → ℤ_[p])) : Continuous (pushforwardRingEquiv g) := up_push_cont p _
theorem pushforwardRingEquiv_groupElement (g : (Fin h → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin h → ℤ_[p])) (a : Fin h → ℤ_[p]) : pushforwardRingEquiv g (th p a) = th p (g a) := pushforward_matrix_th _ a
theorem uniqueFactorizationMonoid_series_ring : UniqueFactorizationMonoid (padicIntMvPowerSeries p h) := AbsoluteGrothendieck.WeightTowerSplitting.Fact.uniqueFactorizationMonoid_padicPowerSeries h
theorem prime_natCast_series_ring : Prime (p : padicIntMvPowerSeries p h) := AbsoluteGrothendieck.WeightTowerSplitting.Fact.prime_natCast_mvPowerSeries
end ProPGrothendieck.CharacterVariety
