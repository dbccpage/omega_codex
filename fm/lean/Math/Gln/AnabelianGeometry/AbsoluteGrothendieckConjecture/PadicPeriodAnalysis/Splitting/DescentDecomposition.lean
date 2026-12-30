import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.DescentDecompositionStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.DescentConstants
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.UniformGrowthBounds
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.BundleProjectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.DenseValueGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RootClusterSplitting.Main

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

theorem descentStepDecomposition_thm : descentStepDecomposition := by
  intro hCP p C' _ _ g G _ _ actC act d hb hS hI m hm
  classical
  have hpr : p.Prime := hb.1
  haveI : CompleteSpace C' := hb.2.1
  haveI : IsAlgClosed C' := hb.2.2.1
  have hp1 : 1 ≤ p := hpr.one_lt.le
  have hp0 : 0 < p := hpr.pos
  obtain ⟨ε', hε1, hε2, hCPB⟩ := hCP p C' g G actC act d hb hS hI m
  obtain ⟨hq0, hq1⟩ := descent_ratio_pos_and_lt_one hp1 hm hε1 hε2
  refine ⟨‖ε'‖ ^ ((1 : ℝ) / (2 * m)), hq0.le, hq1, fun B hBm hSB x L hL hall => ?_⟩
  have hL0 : 0 < L := lt_of_le_of_lt (Nat.cast_nonneg p) hL
  obtain ⟨la', hla1, hla2⟩ := exists_norm_between_lt_div (K := C') hL0 hq0 hq1
  have hla0 : la' ≠ 0 := by
    intro h
    rw [h, norm_zero] at hla1
    linarith
  have hpla : (p : ℝ) < ‖la'‖ := hL.trans hla1
  have hd : ∀ r ∈ admissibleNormRadii C' p, derivationBoundAtRadius d r := fun r hr => derivationBoundAtRadius_of_star hS hr
  have hop : ∀ r ∈ admissibleNormRadii C' p, ∃ s : ℝ, s < ‖la'‖ ∧ ∃ K : ℝ, ∀ w ∈ idempotentBundleSections (B.e r) r,
      ∀ k : ℕ, vectorGaussNorm r ((shiftedConnection B x)^[k] w) ≤ K * s ^ k * vectorGaussNorm r w := by
    intro r hr
    refine ⟨(L + ‖la'‖) / 2, by linarith, ?_⟩
    exact growth_op B (pos_of_mem_admissibleNormRadii hp0 hr) hr (hd r hr) x hL0.le (by linarith) (hall r hr)
  obtain ⟨P₀, hPm, hPdeg, hPc, hNo⟩ := hCPB B hBm hSB x la' hpla hop
  obtain ⟨R, hR⟩ := AbsoluteGrothendieck.main_reps C' P₀ (AbsoluteGrothendieck.normRootRadius ε' P₀.natDegree)
    (Real.rpow_nonneg (norm_nonneg _) _)
  have hε0 : ε' ≠ 0 := by
    intro h
    rw [h, norm_zero] at hε1
    have := Real.rpow_pos_of_pos (by exact_mod_cast hp0 : (0 : ℝ) < p) (-(1 / 2 : ℝ))
    linarith
  have ht : ∀ r ∈ admissibleNormRadii C' p, 1 / r ≤ ‖la'‖ * AbsoluteGrothendieck.normRootRadius ε' P₀.natDegree := by
    intro r hr
    rw [hPdeg]
    exact one_div_le_norm_mul_normRootRadius hp1 hm hε1 hε2 hpla.le hr.1
  obtain ⟨E, hE1, hE2, hE3⟩ := exists_compatible_idempotent_projectors B hp0 x la' hla0 P₀ ε' hε2 hε0 hPm hPc R hR hd ht
    (fun r hr => by
      obtain ⟨No, h1, -, -, -, h5, h6, h7, h8⟩ := hNo r hr
      exact ⟨No, h1, h5, h6, h7, h8⟩)
  obtain ⟨htpos, htle⟩ := descent_radius_pos_and_le (L := L) hp1 hm hε1 hε2 hla0 hla2
  refine ⟨‖la'‖ * AbsoluteGrothendieck.normRootRadius ε' m, R, fun b => x + la' * b, E, htpos, htle, ?_, hE2, hE3⟩
  intro r hr b hb
  have := hE1 r hr b hb
  rw [hPdeg] at this
  exact this

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
