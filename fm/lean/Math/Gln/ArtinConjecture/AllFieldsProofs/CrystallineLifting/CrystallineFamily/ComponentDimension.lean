import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Components.Dimension
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FiniteAlgebraDilation
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime]

theorem comp_dim (C : Const p) (w : ℕ) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] {E : PField p}
    (X : Dom E) (ρ : 𝒦.fixingSubgroup → Mat (2 * C.b) X) (hX : ArtinAllFieldsProofs.CrystallinePath.IsComp 𝒦 (hodge C w) X ρ) :
    ((C.N ^ 2 + Module.finrank ℚ_[p] 𝒦 * (C.N * (C.N - 1) / 2) + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim X :=
  ArtinAllFieldsProofs.CrystallinePath.comp_dim C w 𝒦 X ρ hX
end ArtinAllFieldsProofs.FiniteAlgebraDilation
