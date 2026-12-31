import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.Basic
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.SimplicialKTheory.DualHomologyTheory
namespace ArtinAllFields.ComplexKTheory
open ArtinAllFields.Tr CategoryTheory

theorem exists_theory (p : ℕ) [Fact p.Prime] :
    ∃ (h : HomologyTheory p) (e : ∀ Z, ((h.H 0).obj Z →ₗ[ℤ_[p]] ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) ≃ₗ[ℤ_[p]] PadicCompletedKTheory p Z),
      ∀ (Z' Z : SSet.{0}) (f : Z' ⟶ Z) φ, PadicCompletedKTheory.IsPull p f (e Z' (φ ∘ₗ ((h.H 0).map f).hom)) (e Z φ) := by
  obtain ⟨T⟩ := nonempty_cohomology
  have E := fun i => (Simp.dual T p i).colimitExtension
  exact ⟨Simp.theory E, fun Z => .ofBijective _ (Simp.toHat_bijective E Z), Simp.toHat_isPull E⟩

end ArtinAllFields.ComplexKTheory
