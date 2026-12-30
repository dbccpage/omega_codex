import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.EventualGenusStatement
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.PlacesSurjective

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

variable (U : Ultrafilter ℕ) {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]

theorem ultralimitOfParts_ultralimitFunFieldAE {g : ℤ} (h4 : AeA4 (k := k) (L := L) U g) (h2 : EventualGenusLimitFunctionField (k := k) (L := L) U g)
    (h5 : AeU5 (k := k) (L := L) U g) (h5h : EventualGenusPlaceStatement (k := k) (L := L) U g) :
    UltralimitFunFieldAE (k := k) (L := L) U g := by
  intro hs
  obtain ⟨S, hS⟩ := LimitPlacesAE.a1 hs
  obtain ⟨pl, hpl⟩ := LimitPlacesAE.a3 hs hS
  have hA4 := h4 hs S hS pl hpl
  exact ⟨S, pl, hS, h2 hs S hS pl hpl hA4, hpl, hA4, h5 hs S pl hS hpl hA4,
    h5h hs S pl hS hpl hA4⟩

end UltralimitFunctionField
end G
end PadicSections
