import Gln.ArtinConjecture.GaloisFields.Statements.RelativeHomology.WithoutConnectedness
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.SortingHomotopy.Equivariant
set_option autoImplicit false
open scoped Classical
noncomputable section

theorem ArtinGalois.SmallRelativeCycleSubdivision.sorting_homotopy_holds : ArtinGalois.SmallRelativeCycleSubdivision.PrismSorting := by
  unfold ArtinGalois.SmallRelativeCycleSubdivision.PrismSorting
  intro Z G act m e T φ ty D B hφ hT hty hinv hD hB hDB
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, e⟩
  obtain ⟨a, P, R, ha, hP, hR, hid⟩ := ArtinGaloisProofs.SortingHomotopyCoboundary.core Z G act n T φ ty D B hφ hT hty hinv hD hB (fun f hf => by
    have := hDB f hf
    rw [ArtinGaloisProofs.SortingHomotopyCoboundary.ev_eq, ArtinGaloisProofs.SortingHomotopyCoboundary.ev_eq]
    exact this)
  refine ⟨a, P, R, ha, hP, hR, fun f hf => ?_⟩
  have := hid f hf
  rw [ArtinGaloisProofs.SortingHomotopyCoboundary.ev_eq, ArtinGaloisProofs.SortingHomotopyCoboundary.ev_eq, ArtinGaloisProofs.SortingHomotopyCoboundary.ev_eq, ArtinGaloisProofs.SortingHomotopyCoboundary.ev_eq] at this
  exact this
