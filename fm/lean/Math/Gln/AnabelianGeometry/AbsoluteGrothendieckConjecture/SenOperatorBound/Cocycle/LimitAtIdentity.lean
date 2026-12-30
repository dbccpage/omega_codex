import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Cocycle.NearIdentity
namespace AbsoluteGrothendieck.SenOperatorTraceBound.SenBoundCocycle
open AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.TruncatedMagnusSeries Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {K : Type} [NormedField K] [IsUltrametricDist K] [MulSemiringAction (padicInertiaSubgroup p) K]
  {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] {R : ℕ}
variable (ι : ℤ_[p] →+* K) (c : K) (ρ : H0 →* MulAut F) (b : Fin R → (⊤ : Subgroup F))
  (μ : F → List (Fin R) → ℤ_[p])

theorem co_E_lim (h0 : MagnusCoordinateDifferences p) (hM : IsMagnusSeries₂ p b μ) (hA : isJointlyContinuousAction p H0 F ρ)
    (hiso : ∀ (σ : padicInertiaSubgroup p) (x : K), ‖σ • x‖ = ‖x‖) (hcs : Continuous fun σ : padicInertiaSubgroup p => σ • c)
    (hι : ∀ z, ‖ι z‖ ≤ ‖z‖) (hc0 : 0 < ‖c‖) (hc1 : ‖c‖ < 1) :
    Tendsto (fun σ : H0 => matrixSupNorm (fun w w' => co_E p ι c ρ b μ σ w w' - co_d w w')) (𝓝 1)
      (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨M, hMε⟩ := exists_pow_lt_of_lt_one hε2 hc1
  have hfin : ∀ᶠ σ in 𝓝 (1 : H0), ∀ i : Fin R, ∀ w : W0 R (M + 1),
      dist (co_E p ι c ρ b μ σ w.1 [i]) (co_d w.1 [i]) < ε / 2 := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro w
    have t := (co_E_cont p ι c ρ b μ hM hA hiso hcs hι hc0 w.1 i).tendsto 1
    rw [co_E_one p ι c ρ b μ h0 hM hc0] at t
    exact (Metric.tendsto_nhds.1 t) _ hε2
  filter_upwards [hfin] with σ hσ
  have hcol : ∀ i w, ‖co_E p ι c ρ b μ σ w [i] - co_d w [i]‖ ≤ ε / 2 := by
    intro i w
    by_cases hw : w.length ≤ M + 1
    · rw [← dist_eq_norm]; exact (hσ i ⟨w, hw⟩).le
    · have hd : (co_d w [i] : K) = 0 := if_neg (fun h => by subst h; simp at hw)
      rw [hd, sub_zero]
      calc _ ≤ ‖c‖ ^ (w.length - [i].length) := co_E_le p ι c ρ b μ h0 hM hiso hι hc0 σ w [i]
        _ ≤ ‖c‖ ^ M := pow_le_pow_of_le_one (norm_nonneg _) hc1.le (by simp; omega)
        _ ≤ ε / 2 := hMε.le
  have hall := co_E_close p ι c ρ b μ h0 hM hiso hι hc0 hc1 σ (ε / 2) hε2.le hcol
  have hnn : 0 ≤ matrixSupNorm (fun w w' => co_E p ι c ρ b μ σ w w' - co_d w w') :=
    Real.iSup_nonneg fun w => Real.iSup_nonneg fun w' => norm_nonneg _
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hnn]
  exact lt_of_le_of_lt (Real.iSup_le (fun w => Real.iSup_le (fun w' => hall w' w) hε2.le) hε2.le)
    (half_lt_self hε)
end
end AbsoluteGrothendieck.SenOperatorTraceBound.SenBoundCocycle
