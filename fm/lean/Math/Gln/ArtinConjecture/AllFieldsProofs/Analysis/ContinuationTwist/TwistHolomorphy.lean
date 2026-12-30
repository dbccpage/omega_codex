import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.HolomorphicDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ContinuationTwist.RulesTwistHol
open ArtinSoluble ArtinSoluble.L Filter Topology
set_option linter.unusedSectionVars false
variable {G C V : Type} [CommGroup G] [TopologicalSpace G] [NormedField C] [NormedAddCommGroup V] [NormedSpace C V]

theorem poly_mul (a : G →₀ V) (χ χ₀ : Chars G C) :
    Chars.poly a (χ * χ₀) = Chars.poly (a.sum fun g v => Finsupp.single g ((χ₀ g : C) • v)) χ := by
  classical
  simp only [Chars.poly]
  rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by simp [smul_add])]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [Finsupp.sum_single_index, smul_zero, Units.val_mul, ContinuousMonoidHom.mul_apply]
  rw [mul_smul]

theorem approx_mul {U : Set (Chars G C)} {f : Chars G C → V} (χ₀ : Chars G C) (h : Chars.Approx ((· * χ₀) '' U) f) :
    Chars.Approx U fun χ => f (χ * χ₀) := fun ε hε => by
  obtain ⟨a, ha⟩ := h ε hε
  exact ⟨_, fun χ hχ => by rw [← poly_mul]; exact ha _ ⟨χ, hχ, rfl⟩⟩

theorem affinoid_mul {U : Set (Chars G C)} (hU : Chars.Affinoid U) (χ₀ : Chars G C) : Chars.Affinoid ((· * χ₀) '' U) := by
  refine ⟨fun g => ?_, fun ε hε => ?_⟩
  · obtain ⟨M, hM⟩ := hU.bdd g
    refine ⟨M * ‖(χ₀ g : C)‖, ?_⟩
    rintro _ ⟨χ, hχ, rfl⟩
    simp only [ContinuousMonoidHom.mul_apply, Units.val_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hM χ hχ) (norm_nonneg _)
  · have hc : Continuous fun g => (χ₀ g : C) := Units.continuous_val.comp χ₀.continuous
    have t : ∀ᶠ g in 𝓝 (1 : G), ‖(χ₀ g : C) - 1‖ ≤ ε / 4 := by
      have := (hc.tendsto 1)
      simp only [map_one, Units.val_one] at this
      exact this.eventually (Metric.closedBall_mem_nhds (1 : C) (show (0 : ℝ) < ε / 4 by positivity)) |>.mono fun g h => by
        simpa [Metric.mem_closedBall, dist_eq_norm] using h
    filter_upwards [t, hU.equi (min (ε / 2) 1) (lt_min (by positivity) one_pos)] with g h₀ h₁
    rintro _ ⟨χ, hχ, rfl⟩
    have a := h₁ χ hχ
    have b : ‖(χ g : C)‖ ≤ 2 := by
      calc ‖(χ g : C)‖ = ‖((χ g : C) - 1) + 1‖ := by ring_nf
        _ ≤ ‖(χ g : C) - 1‖ + ‖(1 : C)‖ := norm_add_le _ _
        _ ≤ 1 + 1 := by rw [norm_one]; linarith [a.trans (min_le_right (ε / 2) 1)]
        _ = 2 := by norm_num
    simp only [ContinuousMonoidHom.mul_apply, Units.val_mul]
    calc ‖(χ g : C) * (χ₀ g : C) - 1‖ = ‖(χ g : C) * ((χ₀ g : C) - 1) + ((χ g : C) - 1)‖ := by ring_nf
      _ ≤ ‖(χ g : C)‖ * ‖(χ₀ g : C) - 1‖ + ‖(χ g : C) - 1‖ := (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ 2 * (ε / 4) + ε / 2 := add_le_add (mul_le_mul b h₀ (norm_nonneg _) (by norm_num)) (a.trans (min_le_left _ _))
      _ = ε := by ring

theorem holOn_mul {X X' : Set (Chars G C)} {f : Chars G C → V} (h : ArtinAllFields.EF.An.HolOn X f) (χ₀ : Chars G C)
    (hX : ∀ χ ∈ X', χ * χ₀ ∈ X) : ArtinAllFields.EF.An.HolOn X' fun χ => f (χ * χ₀) := fun U hUX hU =>
  approx_mul χ₀ (h _ (by rintro _ ⟨χ, hχ, rfl⟩; exact hX χ (hUX hχ)) (affinoid_mul hU χ₀))

end ArtinAllFieldsProofs.ContinuationTwist.RulesTwistHol
