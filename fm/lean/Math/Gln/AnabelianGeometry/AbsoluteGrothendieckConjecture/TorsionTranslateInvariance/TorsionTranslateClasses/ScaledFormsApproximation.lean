import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslateClasses.ScaledFormsEstimate

namespace AbsoluteGrothendieck.W72.U
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {d d0 e : ℕ}

theorem exists_beta_scaled_close (G : GaussField₂ p (d0 + 1)) (G' : GaussField₂ p (d + 1)) (ι : Fin (d0 + 1) ↪ Fin (d + 1)) (φ : G.CC →+* G'.CC)
    (hio : ∀ a, φ (G.io a) = G'.io a) (hθ : ∀ j, φ (G.θ j) = G'.θ (ι j))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (η : ℝ) (hη : 0 < η) : ∃ N : ℕ, ∀ i,
      ‖beta p G'.io G'.θ (fun l => rangeScalingFactor (p := p) ι N l • c l) (Pi.single i 1) -
        φ (beta p G.io G.θ (fun j => c (ι j)) (Pi.single i 1))‖ ≤ η := by
  set K : ℝ := ∑ i : Fin (d + 1 + e), ∑ l, ‖c l (toV p (Pi.single i 1))‖ with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hq : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hq0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hη (by linarith : (0 : ℝ) < K + 1)) hq
  refine ⟨N, fun i => (norm_beta_scaled_sub_le G G' ι φ hio hθ N c _).trans ?_⟩
  have hi : ∑ l, ‖c l (toV p (Pi.single i 1))‖ ≤ K + 1 := by
    have := Finset.single_le_sum (f := fun i : Fin (d + 1 + e) => ∑ l, ‖c l (toV p (Pi.single i 1))‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    linarith
  calc ((p : ℝ)⁻¹) ^ N * ∑ l, ‖c l (toV p (Pi.single i 1))‖ ≤ ((p : ℝ)⁻¹) ^ N * (K + 1) :=
        mul_le_mul_of_nonneg_left hi (pow_nonneg hq0 N)
    _ ≤ η := by
        have := (lt_div_iff₀ (by linarith : (0 : ℝ) < K + 1)).1 hN
        linarith

end
end AbsoluteGrothendieck.W72.U
