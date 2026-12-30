import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.OrderedAffineCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_OrderedAffineCover_nonempty_of_compactSpace

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

theorem solution (V : Scheme.{u}) [CompactSpace V] : Nonempty V.OrderedAffineCover := by

  have hcov_all : (Set.univ : Set V) ⊆ ⋃ W : V.affineOpens, (W.1 : Set V) := fun x _ => by
    obtain ⟨W, hWaff, hxW, -⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp V.isBasis_affineOpens
        (show x ∈ (⊤ : V.Opens) from trivial)
    exact Set.mem_iUnion.mpr ⟨⟨W, hWaff⟩, hxW⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun W : V.affineOpens => (W.1 : Set V))
    (fun W => W.1.2) hcov_all

  letI _lo : LinearOrder V.affineOpens := IsWellOrder.linearOrder WellOrderingRel
  refine ⟨{ ι := S, U := fun i => i.1.1, isAffineOpen := fun i => i.1.2, iSup_eq_top := ?_ }⟩
  refine le_antisymm le_top (fun x _ => ?_)
  rcases Set.mem_iUnion₂.mp (hS (Set.mem_univ x)) with ⟨W, hWS, hxW⟩
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨W, hWS⟩, hxW⟩
end S_AlgebraicGeometry_Scheme_OrderedAffineCover_nonempty_of_compactSpace
end FermatProofs
end
section

open AlgebraicGeometry

universe u
theorem AlgebraicGeometry.Scheme.OrderedAffineCover.nonempty_of_compactSpace (V : Scheme.{u}) [CompactSpace V] : Nonempty V.OrderedAffineCover := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_OrderedAffineCover_nonempty_of_compactSpace.solution
end
