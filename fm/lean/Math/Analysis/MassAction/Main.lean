import Analysis.MassAction.ActiveBranchMinimum
import Analysis.MassAction.AffineApproximation
import Analysis.MassAction.AffineCertificateBridge
import Analysis.MassAction.AffineCertificates
import Analysis.MassAction.AffineExistence
import Analysis.MassAction.AffineGlobalGluing
import Analysis.MassAction.AffineGluing
import Analysis.MassAction.AffineLayers
import Analysis.MassAction.AffineLimitSet
import Analysis.MassAction.AffineNeighborhood
import Analysis.MassAction.AffinePolytope
import Analysis.MassAction.AffineSignGap
import Analysis.MassAction.AffineTrajectory
import Analysis.MassAction.BarrierInvariance
import Analysis.MassAction.ClampExtension
import Analysis.MassAction.CompactBounds
import Analysis.MassAction.CompactContinuation
import Analysis.MassAction.CompactInvariance
import Analysis.MassAction.CompleteAffine
import Analysis.MassAction.CutDecomposition
import Analysis.MassAction.CutFlux
import Analysis.MassAction.FiniteMinimum
import Analysis.MassAction.FirstExit
import Analysis.MassAction.FixedMinimum
import Analysis.MassAction.FixedMinimumCertificate
import Analysis.MassAction.FixedMinimumEstimates
import Analysis.MassAction.GlueCurves
import Analysis.MassAction.IntervalChain
import Analysis.MassAction.IntervalGluing
import Analysis.MassAction.LabelTrajectory
import Analysis.MassAction.LayerSequence
import Analysis.MassAction.LocalExistence
import Analysis.MassAction.MassActionFlux
import Analysis.MassAction.MassActionRegularity
import Analysis.MassAction.Model
import Analysis.MassAction.MonomialOrder
import Analysis.MassAction.NetworkApproximation
import Analysis.MassAction.NetworkBarrier
import Analysis.MassAction.ODEConcatenation
import Analysis.MassAction.ODEGlobal
import Analysis.MassAction.ODEUniqueness
import Analysis.MassAction.PlateauCertificate
import Analysis.MassAction.PlateauGeometry
import Analysis.MassAction.PolyhedronGeometry
import Analysis.MassAction.PowerAsymptotics
import Analysis.MassAction.SignTolerance
import Analysis.MassAction.SmallParameter
import Analysis.MassAction.SolutionUniqueness
import Analysis.MassAction.UniformActivity
import Analysis.MassAction.UniformAffineData
import Analysis.MassAction.UniformOffsetDecay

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
