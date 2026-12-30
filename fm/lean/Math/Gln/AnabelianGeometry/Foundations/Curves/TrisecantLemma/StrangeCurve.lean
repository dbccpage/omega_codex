import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TrisecantLemma.CoplanarTangents

noncomputable section

open TensorProduct PadicSections.G.TwoFoldTensorInjectivity

set_option synthInstance.maxHeartbeats 200000

namespace PadicSections.G.StrangeCurve

theorem tangentLinesConcurrent_holds : PadicSections.G.TrisecantLemmaStatement.TangentLinesConcurrent := by
  intro k F Ω _ _ _ _ _ _ hF dr U e₀ e₁ hdr hU htr hex
  obtain ⟨c, hc, hrel⟩ := hex
  have hpos : 0 < Module.finrank k U := by omega
  have : FiniteDimensional k U := Module.finite_of_finrank_pos hpos
  let b := Module.finBasis k U
  by_cases hall : ∀ j j', (b j : F) * dr (b j') = (b j' : F) * dr (b j)
  · exact PadicSections.G.WronskianHyperplane.g_of_all dr U hpos (PadicSections.G.WronskianOnBasis.wronskian_vanishes_of_basis dr U b hall)
  push Not at hall
  obtain ⟨j1, j2, hW⟩ := hall
  obtain ⟨φ, hφ0, hφ1⟩ := PadicSections.G.CoplanarTangents.ext2 k F e₀ e₁ (PadicSections.G.InjectiveOfFree.inj_of_free hF e₀ e₁ htr)
  let x : Fin 4 → Fin (Module.finrank k U) → K2 k F :=
    ![fun j => ι0 k F (b j), fun j => ι0 k F (dr (b j)), fun j => ι1 k F (b j),
      fun j => ι1 k F (dr (b j))]
  obtain ⟨c', hc', hrel'⟩ := PadicSections.G.LinearRelationDescent.rel_down φ c hc x (fun j => by
    have := hrel _ (b j).2
    rw [Fin.sum_univ_four]
    show c 0 * φ (ι0 k F (b j)) + c 1 * φ (ι0 k F (dr (b j))) + c 2 * φ (ι1 k F (b j))
      + c 3 * φ (ι1 k F (dr (b j))) = 0
    rw [hφ0, hφ0, hφ1, hφ1]
    exact this)
  have hR : ∀ j, c' 0 * ι0 k F (b j) + c' 1 * ι0 k F (dr (b j)) + c' 2 * ι1 k F (b j)
      + c' 3 * ι1 k F (dr (b j)) = 0 := fun j => by
    have := hrel' j
    rw [Fin.sum_univ_four] at this
    exact this
  obtain ⟨χ02, hχ0, hχ2⟩ := PadicSections.G.CoplanarTangents.ext2 k F ((ψ k F).comp (ι0 k F)) (g2 k F)
    (inj_pair k F (ι0 k F))
  obtain ⟨χ12, hχ1, hχ2'⟩ := PadicSections.G.CoplanarTangents.ext2 k F ((ψ k F).comp (ι1 k F)) (g2 k F)
    (inj_pair k F (ι1 k F))
  exact PadicSections.G.CoplanarTangents.core dr U b (by omega) j1 j2 hW (ι0 k F) (ι1 k F) (ψ k F) (g2 k F)
    (injψ2 k F) (PadicSections.G.CoplanarTangents.inj01ψ k F) χ02 χ12 hχ0 hχ2 hχ1 hχ2' c' hc' hR

end PadicSections.G.StrangeCurve
