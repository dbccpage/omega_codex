import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.Statement

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K]

theorem isUnramifiedGeometricCharacter_congr {n : ℕ} {L : Subfield (Cl K)} {χ χ' : GK K → Cl K} (h : IsUnramifiedGeometricCharacter n L χ)
    (he : ∀ g ∈ GeometricGroupOfSubfield L, χ' g = χ g) : IsUnramifiedGeometricCharacter n L χ' := by
  obtain ⟨h1, h2, ⟨N, hN, h3⟩, h4⟩ := h
  refine ⟨fun g hg g' hg' => ?_, fun g hg => ?_, ⟨N, hN, fun g hgN hg => ?_⟩,
    fun w hw g hg hi => ?_⟩
  · have hm : g * g' ∈ GeometricGroupOfSubfield L := fun x hx => by
      rw [AlgEquiv.mul_apply, hg' x hx, hg x hx]
    rw [he _ hm, he _ hg, he _ hg', h1 g hg g' hg']
  · rw [he _ hg]; exact h2 g hg
  · rw [he _ hg]; exact h3 g hgN hg
  · rw [he _ hg]; exact h4 w hw g hg hi

theorem isUnramifiedGeometricCharacter_one (n : ℕ) (L : Subfield (Cl K)) : IsUnramifiedGeometricCharacter n L (fun _ => (1 : Cl K)) :=
  ⟨fun _ _ _ _ => (mul_one 1).symm, fun _ _ => one_pow n, ⟨⊤, isOpen_univ, fun _ _ _ => rfl⟩,
    fun _ _ _ _ _ => rfl⟩

end G
end PadicSections
