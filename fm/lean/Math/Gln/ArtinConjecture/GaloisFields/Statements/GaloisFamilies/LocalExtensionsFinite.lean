import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystem
set_option autoImplicit false
namespace ArtinGalois.ReciprocityTheoremAssembly
def LocFin : Prop := ∀ (p : ℕ) [Fact p.Prime] (d : ℕ), ∃ E : IntermediateField ℚ_[p] (DworkFamily.St.Ql p), FiniteDimensional ℚ_[p] E ∧
  ∀ α : DworkFamily.St.Ql p, (minpoly ℚ_[p] α).natDegree ≤ d → α ∈ E
end ArtinGalois.ReciprocityTheoremAssembly
