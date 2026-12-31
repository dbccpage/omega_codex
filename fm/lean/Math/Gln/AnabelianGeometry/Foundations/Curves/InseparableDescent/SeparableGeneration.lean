import Mathlib

noncomputable section

open Classical IntermediateField

namespace PadicSections.G.GeneratorsOfSeparable

theorem gen_of_sep {E : Type} [Field E] (p : ℕ) (hp : p.Prime) [CharP E p] (Ep : Subfield E)
    (hEp : ∀ c : E, c ^ p ∈ Ep) (s : Finset E)
    [Algebra.IsSeparable (Subfield.closure (s : Set E)) E] :
    Subfield.closure ((Ep : Set E) ∪ s) = ⊤ := by
  set K₀ := Subfield.closure (s : Set E)
  have hc : CharP K₀ p := (RingHom.charP_iff_charP (algebraMap K₀ E) p).2 inferInstance
  have : Fact p.Prime := ⟨hp⟩
  have he : ExpChar K₀ p := ExpChar.prime hp
  rw [eq_top_iff]
  intro y _
  have h := adjoin_eq_adjoin_pow_expChar_pow_of_isSeparable' K₀ E ({y} : Set E) p 1
  have hy : y ∈ adjoin K₀ ((· ^ p ^ 1) '' ({y} : Set E)) := h ▸ mem_adjoin_simple_self K₀ y
  rw [Set.image_singleton, pow_one] at hy
  have hle : Subfield.closure (Set.range (algebraMap K₀ E) ∪ {y ^ p}) ≤
      Subfield.closure ((Ep : Set E) ∪ s) := by
    rw [Subfield.closure_le]
    rintro z (⟨w, rfl⟩ | hz)
    · exact Subfield.closure_mono Set.subset_union_right w.2
    · rw [Set.mem_singleton_iff.1 hz]; exact Subfield.subset_closure (Or.inl (hEp y))
  exact hle hy

end PadicSections.G.GeneratorsOfSeparable
