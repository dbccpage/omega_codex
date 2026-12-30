import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenTransport.ConjugateAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.PowerSeries.LogarithmAction
namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules
  AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃ AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.SenSplittingMarkedGroup.O MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h h' R R' : ℕ}

def semilinearPushforwardVec (σ0 : padicAbsGaloisGroup p) (M : Fin h → Fin h' → ℤ_[p]) (v : Fin R → padicComplexPowerSeries p h) :
    Fin R → padicComplexPowerSeries p h' := fun i => twistedSubstitutionCp p σ0 M (v i)

theorem semilinearVectorAction_pushforward {act : OpenInertiaAction p h} {act' : OpenInertiaAction p h'} {σ0 : padicAbsGaloisGroup p} {κ : padicInertiaSubgroup p ≃* padicInertiaSubgroup p}
    {M : Fin h → Fin h' → ℤ_[p]} {H : Subgroup (padicInertiaSubgroup p)}
    (hint : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1)
    (hint' : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h'), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act' σ a i‖ ≤ 1)
    (hC : IsConjugationBy p σ0 κ) (hI : IntertwinesAlong₂ p act act' κ M H)
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)}
    {U' : padicInertiaSubgroup p → Matrix (Fin R') (Fin R') (padicIntMvPowerSeries p h')}
    (Φ : Matrix (Fin R') (Fin R) (padicComplexPowerSeries p h')) {τ : padicInertiaSubgroup p} (hτ : τ ∈ H)
    (hEq : Φ * ((U τ).map (psh p M)).map (MvPowerSeries.map (rankOneBaseCp p).ι) =
        cocycleOverPadicComplex p U' (κ τ) * Φ.map (semilinearSeriesAction₂ p act' (κ τ))) (v : Fin R → padicComplexPowerSeries p h) :
    semilinearVectorAction₂ p act' U' (κ τ) (Φ.mulVec (semilinearPushforwardVec σ0 M v)) =
      Φ.mulVec (semilinearPushforwardVec σ0 M (semilinearVectorAction₂ p act U τ v)) := by
  unfold semilinearVectorAction₂
  have h1 : (fun i => semilinearSeriesAction₂ p act' (κ τ) (Φ.mulVec (semilinearPushforwardVec σ0 M v) i)) =
      (Φ.map (semilinearSeriesAction₂ p act' (κ τ))).mulVec (semilinearPushforwardVec σ0 M fun j => semilinearSeriesAction₂ p act τ (v j)) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [action_eq_powerSeriesActionRingHom, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← action_eq_powerSeriesActionRingHom, ← action_eq_powerSeriesActionRingHom]
    exact congrArg _ (act_th hint hint' hC hI hτ (v j))
  rw [h1, Matrix.mulVec_mulVec, ← hEq, ← Matrix.mulVec_mulVec]
  congr 1
  funext i
  simp only [semilinearPushforwardVec, Matrix.mulVec, dotProduct, Matrix.map_apply, cocycleOverPadicComplex]
  rw [← semilinearPushforwardRingHom_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, semilinearPushforwardRingHom_apply, semilinearPushforwardRingHom_apply, semilinear_pushforward_map_iota]

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport
