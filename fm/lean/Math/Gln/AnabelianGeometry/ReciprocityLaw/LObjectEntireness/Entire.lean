import Gln.AnabelianGeometry.ReciprocityLaw.LObjectEntireness.Places

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntireness
open NumberField

theorem entireInduced : EntireInduced := by
  classical
  rintro K L _ _ _ _ _ p N _ ρ ι ⟨S₀, f, ⟨Q, c, hQ, hf⟩, entire⟩ T
  let S := T ∪ S₀.image (·.under (𝓞 K))
  obtain ⟨S', hS'⟩ := exists_finset_above L S
  have mem (w) (hw : w ∈ S₀) : w.under (𝓞 K) ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)
  have one (w) (hw : w ∉ S₀) : (Q w).coeff 0 = 1 := by
    obtain ⟨σ, hσ⟩ := Galois.exists_isFrobenius w
    rw [← (hQ w hw).2 σ hσ, Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev]
  obtain ⟨c', E, hE, h⟩ := exists_hasProd_of_subset ι (fun w hw => (hS' w).2 (mem w hw)) one hf
  refine ⟨S, Q, c', f * E, Finset.subset_union_left, entire.mul hE,
    fun v hv w => hQ _ fun hw => hv (w.under_eq ▸ mem _ hw), fun s hs => ?_⟩
  simp only [eulerFactor_induced]
  exact hasProd_above hS' (fun w => eulerFactor ι w (Q w) s) (h s hs)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntireness
