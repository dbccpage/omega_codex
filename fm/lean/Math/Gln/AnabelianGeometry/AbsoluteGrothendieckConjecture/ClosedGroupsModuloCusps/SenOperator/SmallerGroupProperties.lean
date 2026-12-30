import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.GradedSenMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.RestrictedAction

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.UnconditionalSenOperator
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Ex MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem galois_condition_restrictToOpenSubgroup {h R : ℕ} {act : OpenInertiaAction p h} {G : Subgroup (padicInertiaSubgroup p)} {hG : IsOpen (G : Set (padicInertiaSubgroup p))}
    {hle : G ≤ act.G} {H0 : Subgroup (padicInertiaSubgroup p)} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {Q Q' : Prop}
    (hD : GalQ p act H0 U Q) (hQ : Q') : GalQ p (restrictToOpenSubgroup act G hG hle) (H0 ⊓ G) U Q' := by
  refine ⟨⟨hD.1.1.inter hG, inf_le_right⟩, hD.2.1, fun σ hσ τ hτ => ?_, fun k => ?_, hQ⟩
  · rw [restrictToOpenSubgroup_sub hσ.2]
    exact hD.2.2.1 σ hσ.1 τ hτ.1
  · exact (hD.2.2.2.1 k).mono fun σ h1 hσ => h1 hσ.1

theorem restrictToOpenSubgroup_change_weight_one_forms {d e R : ℕ} {act : OpenInertiaAction p (d + 1 + e)} {G : Subgroup (padicInertiaSubgroup p)} {hG : IsOpen (G : Set (padicInertiaSubgroup p))}
    {hle : G ≤ act.G} {c c' : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))}
    {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))} {δ : Fin R → Fin (d + 1 + e) → ℤ_[p]}
    {S : Set (Fin R → padicIntMvPowerSeries p (d + 1 + e))} {lam : Fin (d + 1 + e) → ℂ_[p]}
    (μ : Fin (d + 1) → Fin (d + 1) → ℂ_[p])
    (hμ : ∀ j i, c' j (Pi.single i 1) = ∑ k, μ j k * c k (Pi.single i 1)) (hJ : CorrectedJetsCondition p act c up U T δ S lam) :
    CorrectedJetsCondition p (restrictToOpenSubgroup act G hG hle) c' up U T δ S lam := by
  refine ⟨⟨fun j => ?_, hJ.1.2⟩, fun t u hl n ζ hζ => ?_⟩
  · simp only [hμ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← mul_zero (μ j k), ← hJ.1.1 k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h1 : ∀ i, ∑ k, C (c k (Pi.single i 1)) * (∑ j, C (μ j k) * t j) =
      ∑ j, (C (c' j (Pi.single i 1)) : padicComplexPowerSeries p (d + 1 + e)) * t j := fun i => by
    simp only [hμ, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 : Thc (R := R) p c (fun k => ∑ j, C (μ j k) * t j) = Thc p c' t := by
    funext T la v
    simp only [Thc, senDerivation₂, h1]
  obtain ⟨y, hy⟩ := hJ.2 (fun k => ∑ j, C (μ j k) * t j) u (fun i => by rw [h1]; exact hl i) n ζ hζ
  refine ⟨y, fun k => ?_⟩
  obtain ⟨H, hH, -, h3, N, K, L, a, m, w, v, g1, g2, g3, g4, g5, g6⟩ := hy k
  refine ⟨H ⊓ G, hH.inter hG, inf_le_right, fun σ hσ => ?_, N, K, L, a, m, w, v, g1, g2, g3, h2 ▸ g4, g5,
    fun σ hσ l => ?_⟩
  · rw [restrictToOpenSubgroup_mat hσ.2]
    exact h3 σ hσ.1
  · rw [omv_restrictToOpenSubgroup U hσ.2]
    exact g6 σ hσ.1 l

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.UnconditionalSenOperator
