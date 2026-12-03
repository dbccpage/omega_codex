import analysis.mass_action.ActiveBranchMinimum
import analysis.mass_action.AffineApproximation
import analysis.mass_action.AffineCertificateBridge
import analysis.mass_action.AffineCertificates
import analysis.mass_action.AffineExistence
import analysis.mass_action.AffineGlobalGluing
import analysis.mass_action.AffineGluing
import analysis.mass_action.AffineLayers
import analysis.mass_action.AffineLimitSet
import analysis.mass_action.AffineNeighborhood
import analysis.mass_action.AffinePolytope
import analysis.mass_action.AffineSignGap
import analysis.mass_action.AffineTrajectory
import analysis.mass_action.BarrierInvariance
import analysis.mass_action.ClampExtension
import analysis.mass_action.CompactBounds
import analysis.mass_action.CompactContinuation
import analysis.mass_action.CompactInvariance
import analysis.mass_action.CompleteAffine
import analysis.mass_action.CutDecomposition
import analysis.mass_action.CutFlux
import analysis.mass_action.FiniteMinimum
import analysis.mass_action.FirstExit
import analysis.mass_action.FixedMinimum
import analysis.mass_action.FixedMinimumCertificate
import analysis.mass_action.FixedMinimumEstimates
import analysis.mass_action.GlueCurves
import analysis.mass_action.IntervalChain
import analysis.mass_action.IntervalGluing
import analysis.mass_action.LabelTrajectory
import analysis.mass_action.LayerSequence
import analysis.mass_action.LocalExistence
import analysis.mass_action.MassActionFlux
import analysis.mass_action.MassActionRegularity
import analysis.mass_action.Model
import analysis.mass_action.MonomialOrder
import analysis.mass_action.NetworkApproximation
import analysis.mass_action.NetworkBarrier
import analysis.mass_action.ODEConcatenation
import analysis.mass_action.ODEGlobal
import analysis.mass_action.ODEUniqueness
import analysis.mass_action.PlateauCertificate
import analysis.mass_action.PlateauGeometry
import analysis.mass_action.PolyhedronGeometry
import analysis.mass_action.PowerAsymptotics
import analysis.mass_action.SignTolerance
import analysis.mass_action.SmallParameter
import analysis.mass_action.SolutionUniqueness
import analysis.mass_action.UniformActivity
import analysis.mass_action.UniformAffineData
import analysis.mass_action.UniformOffsetDecay

namespace OAI

noncomputable section

namespace Problem326

theorem compact_convex_invariant_polytope :
    ∀ (d : ℕ) (N : ReactionNetwork d) (κ : Reaction N → ℝ),
      0 < d → WeaklyReversible N → (∀ e, 0 < κ e) →
      ∀ x0 : Fin d → ℝ, PositiveState x0 →
      ∃ K : Set (Fin d → ℝ),
        IsCompact K ∧ Convex ℝ K ∧ IsFinitePolyhedron K ∧
        x0 ∈ K ∧ K ⊆ {x | PositiveState x} ∧ IsForwardInvariant N κ K := by
  intro d N κ _ hweak hκ x0 hx0
  apply BarrierConstruction.compact_convex_invariant_polytope_of_uniform ?_
    N κ hweak hκ x0 hx0
  exact Affine.uniform_affine_data_of_full_certificates
    (fun E hE => Affine.exists_fullCertificate d (-1) 1 E (by norm_num)
      (fun r _ => hE r))

theorem global_bounded_persistent_solution :
    ∀ (d : ℕ) (N : ReactionNetwork d) (κ : Reaction N → ℝ),
      0 < d → WeaklyReversible N → (∀ e, 0 < κ e) →
      ∀ x0 : Fin d → ℝ, PositiveState x0 →
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
        (∃ x : ℝ → (Fin d → ℝ), IsGlobalForwardSolution N κ x0 x) ∧
        ∀ x : ℝ → (Fin d → ℝ), IsGlobalForwardSolution N κ x0 x →
        ∀ t : ℝ, 0 ≤ t → ∀ i : Fin d, ε ≤ x t i ∧ x t i ≤ ε⁻¹ := by
  intro d N κ hd hweak hκ x0 hx0
  obtain ⟨K, hK, _, _, hxK, hpos, hinv⟩ :=
    compact_convex_invariant_polytope d N κ hd hweak hκ x0 hx0
  exact global_bounds_of_compact_invariant N κ x0 hK hxK hpos hinv

end Problem326

end

end OAI
