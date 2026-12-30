import Gln.ArtinConjecture.GaloisFields.Topology.FanTriangulation.NeighbourhoodTriangulation
import Gln.ArtinConjecture.GaloisFields.Topology.FanTriangulation.FineImpliesSmall
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FineTriangulationFan
open ArtinGalois.Z ArtinGalois.FundamentalChainSplit ArtinGalois.SmallTriangulationOrientation ArtinGalois.NeighbourhoodTriangulation ArtinGalois.LoewnerFineOrderedFan

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def OrbitSimplexSelection : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
    (o : Fin (Fintype.card X.ι) ≃ X.ι) (c' ε : ℝ) (T : Set (Fin (Fintype.card X.ι) → X.Z)), X.Std → 0 < c' →
    IsOrderedFanNearRegion X o c' ε T → ∃ R, IsNeighborhoodTriangulation X o c' R ∧ ∀ σ ∈ orb X R, Fine X ε σ

theorem triFine_of (h1 : OFanEx) (h2 : OrbitSimplexSelection) : TriFine := by
  intro hC K _ _ N X o hstd c' hc' ε hε
  obtain ⟨T, hT⟩ := h1 hC K N X o hstd c' hc' ε hε
  exact h2 K N X o c' ε T hstd hc' hT

theorem nhdsTriangulation_of_fan_of_orbitSelection (h1 : OFanEx) (h2 : OrbitSimplexSelection) : NeighbourhoodTriangulationExists := join (triFine_of h1 h2) fineSmall

end ArtinGaloisProofs.FineTriangulationFan
