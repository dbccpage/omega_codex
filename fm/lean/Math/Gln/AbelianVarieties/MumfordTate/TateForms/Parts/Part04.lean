import Gln.AbelianVarieties.MumfordTate.TateForms.Parts.Part05
open Matrix
noncomputable section
namespace MumfordTateTateForms.LU
theorem basStmt : BasStmt := by
  intro l _ R _ O
  set V : Submodule ℤ_[l] (R → ℤ_[l]) := Submodule.span ℤ_[l] O with hV
  haveI : Module.Finite ℤ_[l] V := Module.IsNoetherian.finite ℤ_[l] V
  haveI : Module.FinitePresentation ℤ_[l] V := Module.finitePresentation_of_finite ℤ_[l] V
  haveI : Module.Free ℤ_[l] V := Module.free_of_finite_type_torsion_free'
  let ι := ((↑) : V → R → ℤ_[l]) ⁻¹' O
  let w : ι → V := Subtype.val
  have hw : Submodule.span ℤ_[l] (Set.range w) = ⊤ := by
    simp only [w, Subtype.range_coe]
    exact Submodule.span_span_coe_preimage
  obtain ⟨κ, a, b, hb⟩ := Module.exists_basis_of_span_of_flat w hw
  haveI : Finite κ := Module.Finite.finite_basis b
  letI : Fintype κ := Fintype.ofFinite κ
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  have hfin : Module.finrank ℤ_[l] V = Fintype.card κ := Module.finrank_eq_card_basis b
  refine ⟨Fintype.card κ, fun k => (b (e k) : R → ℤ_[l]), ?_, ?_, ?_, ?_⟩
  · intro k
    show ((b (e k) : V) : R → ℤ_[l]) ∈ O
    rw [hb]
    exact (a (e k)).2
  · have h1 : LinearIndependent ℤ_[l] (b ∘ e) := b.linearIndependent.comp e e.injective
    exact h1.map' V.subtype (Submodule.ker_subtype V)
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact (b (e k)).2
    · have h2 : Set.range (fun k => (b (e k) : R → ℤ_[l])) = V.subtype '' Set.range b := by
        ext x
        simp only [Set.mem_range, Set.mem_image, Submodule.subtype_apply]
        constructor
        · rintro ⟨k, rfl⟩
          exact ⟨b (e k), ⟨e k, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
          exact ⟨e.symm j, by simp⟩
      rw [h2, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  · intro m v hvO hv
    let u : Fin m → V := fun i => ⟨v i, Submodule.subset_span (hvO i)⟩
    have hu : LinearIndependent ℤ_[l] u := by
      apply LinearIndependent.of_comp V.subtype
      exact hv
    have := hu.fintype_card_le_finrank
    simpa [hfin] using this
end MumfordTateTateForms.LU
