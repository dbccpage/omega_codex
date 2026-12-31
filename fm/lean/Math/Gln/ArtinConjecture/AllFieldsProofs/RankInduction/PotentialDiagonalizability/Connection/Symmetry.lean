import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem connectsWithin_symm (M : PadicCoeffField p) {ρ ρ' : LRep p n} (h : ConnectsWithin M ρ ρ') : ConnectsWithin M ρ' ρ := by
  unfold ConnectsWithin at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    refine .head ?_ ih
    rcases hs with (⟨H, X, h1, h2, h3, h4, h5⟩ |
      ⟨H, X, 𝒜, r, Mw, x, y, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩)
    · exact .inl ⟨H, X⁻¹, h1, PadicHodge.crys_conj (PadicHodge.bas p).law X h1.1 le_rfl h5 h2, h4, h3,
        fun g hg => by rw [h5 g hg]; group⟩
    · exact .inr ⟨H, X, 𝒜, r, Mw, y, x, h1, h2, h3, h4, h5, h6, h7, h9, h8⟩
end ArtinAllFieldsProofs.PotentialDiagonalisability
