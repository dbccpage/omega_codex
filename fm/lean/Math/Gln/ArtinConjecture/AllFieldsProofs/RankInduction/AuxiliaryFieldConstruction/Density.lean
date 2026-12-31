import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AuxiliaryFieldConstruction.Defs
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.DeRhamDensity.CoordinateDensity
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.DeRhamDensity.InvariantUniformiser
noncomputable section
namespace ArtinAllFieldsProofs.AuxiliaryFieldChoice
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem dense5 (𝒦 : PField p) (π : PadicAlgCl p) (x : PadicHodge.Fl p) (h : CompatibleRootsHypotheses 𝒦 π x) (M : PField p)
    (hM : IsPlainTowerUnion 𝒦 π x M) (hE : ExInt M) : Dense5 x M := by
  have hfix := hM.fix
  have hπM : π ∈ M := by
    rcases h.unif with rfl | hu
    · exact natCast_mem M p
    · exact hM.le hu.1
  obtain ⟨U, hU⟩ := ArtinAllFieldsProofs.BdRPlusDensity.unif_assoc h
  have hcl : ∀ K N : ℕ, ∃ a ∈ M,
      ArtinAllFieldsProofs.BdRPlusDensity.IsNearZeroDeRham K N ((PadicHodge.aD p (PadicHodge.tm x) - PadicHodge.G.fD p π) - PadicHodge.G.fD p a) := by
    intro K N
    obtain ⟨a, haM, r, d, e⟩ := ArtinAllFieldsProofs.BdRPlusDensity.exists_approx_teichmuller_mem hfix hE K N
    refine ⟨a - π, sub_mem haM hπM, r, d, ?_⟩
    rw [map_sub]; linear_combination e
  have hσu : ∀ s ∈ M.fixingSubgroup, PadicHodge.σDp s (PadicHodge.aD p (PadicHodge.tm x) - PadicHodge.G.fD p π) =
      PadicHodge.aD p (PadicHodge.tm x) - PadicHodge.G.fD p π := by
    intro s hs
    have h1 : PadicHodge.σA s (PadicHodge.tm x) = PadicHodge.tm x :=
      (WittVector.map_teichmuller p _ _).trans (congrArg _ (hfix s hs))
    rw [map_sub, PadicHodge.G.galois_ainfToBdRPlus, h1, ArtinAllFieldsProofs.BdRPlusDensity.deRhamGalois_fixes_of_mem hs hπM]
  exact ⟨fun A _ _ hA y hy κ m => ArtinAllFieldsProofs.BdRPlusDensity.exists_smooth_fixed_approx hE (U := ↑U) (V := ↑U⁻¹) U.mul_inv
      hU.symm hσu hcl A hA y hy κ m,
    fun κ m => ArtinAllFieldsProofs.BdRPlusDensity.exists_approx_teichmuller_mem hfix hE κ m⟩

end ArtinAllFieldsProofs.AuxiliaryFieldChoice
