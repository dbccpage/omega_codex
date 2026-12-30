import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TorsionPointFibre.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.SemilinearReduction

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TorsionPointFibre
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix
open AbsoluteGrothendieck.L0 (chi dZ shift eps)
open AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂ AbsoluteGrothendieck.TransportRankOne.Fl
noncomputable section
variable {p : ℕ} [Fact p.Prime]
attribute [local irreducible] evZ

theorem Cz_eq_span_range_vz {h R q : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) {S : Set (Fin R → padicIntMvPowerSeries p h)}
    {W : Fin q → Fin R → padicIntMvPowerSeries p h}
    (hS : Submodule.span (padicIntMvPowerSeries p h) S = Submodule.span (padicIntMvPowerSeries p h) (Set.range W)) :
    ValueSpanAtPoint p S ζ = Submodule.span ℂ_[p] (Set.range fun i => vz p ζ (W i)) := by
  have e : ValueSpanAtPoint p (Set.range W) ζ = Submodule.span ℂ_[p] (Set.range fun i => vz p ζ (W i)) := by
    rw [ValueSpanAtPoint, ← Set.range_comp]; rfl
  rw [← e]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;> rintro _ ⟨m, hm, rfl⟩ <;>
    refine vz_mem_Cz_of_mem_span (torsionTranslationRingHom_main p) hζ ?_
  exacts [hS ▸ Submodule.subset_span hm, hS ▸ Submodule.subset_span hm]

theorem exists_isFibreCoordinates_mod_stable_lines (hp : 3 ≤ p) {d e R q : ℕ} {act c up U T δ S lam} (hB : ClosedSurfaceClasses.IsFreeSenModuleWithJetCondition p d e R act c up U T δ S lam)
    {H0 : Subgroup (padicInertiaSubgroup p)} (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p)))
    (hδ : ∀ σ ∈ H0, ∀ m, dZ p δ (auxiliaryActionDatum p act U σ m) = openActionSubst p act σ (dZ p δ m))
    {W : Fin q → Fin R → padicIntMvPowerSeries p (d + 1 + e)}
    (hS : Submodule.span (padicIntMvPowerSeries p (d + 1 + e)) S = Submodule.span (padicIntMvPowerSeries p (d + 1 + e)) (Set.range W))
    (hd : ∀ i, dZ p δ (W i) = 0) (hW : ∀ σ ∈ H0, ∀ i, ∃ f : padicIntMvPowerSeries p (d + 1 + e), auxiliaryActionDatum p act U σ (W i) = f • W i)
    {ζ : Fin (d + 1 + e) → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) :
    ∃ (H : Subgroup (padicInertiaSubgroup p)) (n : ℕ) (π : (Fin R → ℂ_[p]) →ₗ[ℂ_[p]] (Fin n → ℂ_[p])) (w : Fin n → ℕ)
      (dl : Fin n → ℂ_[p]) (y : Fin R → ℂ_[p]), H ≤ H0 ∧ IsFibreCoordinates p act U ζ (T.map (evZ p ζ)) (dv p δ ζ)
        (Submodule.span ℂ_[p] (Set.range fun i => vz p ζ (W i))) H π w dl y := by
  classical
  have hm : ∀ m ∈ S, ∃ k : Fin q → padicIntMvPowerSeries p (d + 1 + e), ∑ i, k i • W i = m := fun m hm =>
    (Submodule.mem_span_range_iff_exists_fun _).1 (hS ▸ Submodule.subset_span hm)
  rw [← Cz_eq_span_range_vz hζ hS]
  refine torsion_fibre_mod_values p hp d e R act c up U T δ S lam hB H0 hH0 hδ (fun m h => ?_) (fun σ hσ m h => ?_) ζ hζ
  · obtain ⟨k, rfl⟩ := hm m h
    have : dZ p δ (∑ i, k i • W i) = ∑ i, k i * dZ p δ (W i) := by
      simp only [dZ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    simp [this, hd]
  · obtain ⟨k, rfl⟩ := hm m h
    let φ : (Fin R → padicIntMvPowerSeries p (d + 1 + e)) →+ Fin R → padicIntMvPowerSeries p (d + 1 + e) :=
      AddMonoidHom.mk' (auxiliaryActionDatum p act U σ) (OpenGroupFoxCalculus.omv_add act U σ)
    rw [hS, show auxiliaryActionDatum p act U σ _ = φ _ from rfl, map_sum]
    refine sum_mem fun i _ => ?_
    obtain ⟨f, hf⟩ := hW σ hσ i
    rw [show φ _ = auxiliaryActionDatum p act U σ _ from rfl, OpenGroupFoxCalculus.omv_smul_semilinear, hf]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TorsionPointFibre
