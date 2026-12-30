import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisDescent.GeometricExtension
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisDescent.CommutingStatements

noncomputable section

namespace PadicSections
namespace G

theorem descentCommutesGeometric_holds : DescentCommutesGeometric := by
  intro p l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ S₁ S₂ g₁ g₂ al th hD g hg x
  obtain ⟨_, al', hov, _, th', hcomm, hag⟩ := hD
  obtain ⟨g', hg'⟩ := exists_extension_to_proL g hg
  have hx : (x : AlgebraicClosure K₂) ∈ proL ka₂ K₂ l := hcProL_le_proL ka₂ K₂ l S₂ x.2
  have hgx : ((g x : hcM ka₂ K₂ l S₂) : AlgebraicClosure K₂) ∈ proL ka₂ K₂ l :=
    hcProL_le_proL ka₂ K₂ l S₂ (g x).2
  have hy : ((th x : hcM ka₁ K₁ l S₁) : AlgebraicClosure K₁) ∈ proL ka₁ K₁ l :=
    hcProL_le_proL ka₁ K₁ l S₁ (th x).2
  apply Subtype.ext
  have h1 := hov g' g hg' _ hy (th x).2
  have h2 : (⟨_, hy⟩ : proL ka₁ K₁ l) = th' ⟨x, hx⟩ := Subtype.ext (hag x hx)
  have h3 : g' ⟨x, hx⟩ = ⟨_, hgx⟩ := Subtype.ext (hg' _ hx x.2)
  rw [hag (g x) hgx, ← h1, h2, hcomm, h3]

end G
end PadicSections

end
