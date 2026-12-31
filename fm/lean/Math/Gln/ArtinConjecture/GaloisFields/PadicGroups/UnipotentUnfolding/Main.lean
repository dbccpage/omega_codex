import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnipotentUnfolding.RowColumnUnfolding
set_option autoImplicit false
open MeasureTheory

theorem ArtinGalois.LocalZetaUnfolding.swap_holds : ArtinGalois.LocalZetaUnfolding.Swap := by
  unfold ArtinGalois.LocalZetaUnfolding.Swap
  intro _ x n D F hn hF
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact ⟨fun hN t ht => ArtinGaloisProofs.z6swap.part1 D hF hN ht, fun hN h => ArtinGaloisProofs.z6swap.part2 D hF hN h⟩
