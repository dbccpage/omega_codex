import Mathlib

noncomputable section
open Classical
namespace PadicSections.G.ThetaVarieties

theorem trdeg_lt_aleph0_of_fg {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω)
    (h : L.FG) : Algebra.trdeg K L < Cardinal.aleph0 := by
  obtain ⟨S, hS⟩ := h
  let s : Set L := Subtype.val ⁻¹' (S : Set Ω)
  have hs : s.Finite := (S.finite_toSet.preimage Subtype.val_injective.injOn)
  have hSL : (S : Set Ω) ⊆ L := by rw [← hS]; exact IntermediateField.subset_adjoin K _
  have himg : L.val '' s = (S : Set Ω) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hSL hx⟩, hx, rfl⟩
  have hmap : (Algebra.adjoin K s).map L.val = Algebra.adjoin K (S : Set Ω) := by
    rw [AlgHom.map_adjoin, himg]
  have alg : Algebra.IsAlgebraic (Algebra.adjoin K s) L := by
    constructor
    intro x
    have hx : (x : Ω) ∈ IntermediateField.adjoin K (S : Set Ω) := by rw [hS]; exact x.2
    obtain ⟨a, ha, b, hb, hab⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
    rw [← hmap] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    by_cases hb0 : b' = 0
    · have : x = 0 := by
        apply Subtype.val_injective
        rw [hab, hb0]; simp
      rw [this]; exact isAlgebraic_zero
    · refine ⟨Polynomial.C ⟨b', hb'⟩ * Polynomial.X - Polynomial.C ⟨a', ha'⟩, ?_, ?_⟩
      · intro h0
        have := congrArg (Polynomial.coeff · 1) h0
        simp at this
        exact hb0 (congrArg Subtype.val this)
      · have hb0' : (b' : Ω) ≠ 0 := fun h => hb0 (Subtype.val_injective h)
        simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        apply Subtype.val_injective
        change (b' : Ω) * x - a' = 0
        rw [hab]
        change (b' : Ω) * ((a' : Ω) / (b' : Ω)) - a' = 0
        field_simp
        ring
  calc Algebra.trdeg K L ≤ Cardinal.mk s := Algebra.IsAlgebraic.trdeg_le_cardinalMk K s
    _ < Cardinal.aleph0 := Cardinal.lt_aleph0_iff_set_finite.mpr hs

end PadicSections.G.ThetaVarieties
