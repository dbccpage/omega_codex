import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.QuotientGenus.WildPart01
import Gln.AnabelianGeometry.Foundations.Curves.TorsionFaithful.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.PlaceBelow02
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem coe_mem_riemannRoch_poleDivisor_iff [IsAlgClosed k] (hF : IsFunField k F) (E : IntermediateField k F)
    (hE : IsFunField k E) {x0 : E} {D0 : HDiv k E} (hD0 : IsDivOf k E x0 D0) {D : HDiv k F}
    (hD : IsDivOf k F (x0 : F) D) (m : ℕ) (f0 : E) :
    (f0 : F) ∈ LSp (m • PadicSections.O.DivisorPolePart₂ D) ↔ f0 ∈ LSp (m • PadicSections.O.DivisorPolePart₂ D0) := by
  rw [mem_riemannRochSpace_iff_inL₃, mem_riemannRochSpace_iff_inL₃, mem_riemannRoch_poleDivisor_iff hF hD, mem_riemannRoch_poleDivisor_iff hE hD0]
  have hm : ∀ (P : HPlace k F) (y : E), y ∈ (VBelowMap.placeBelowAlongEmbedding hE hF E.val P).1 ↔ (y : F) ∈ P.1 :=
    fun _ _ => Iff.rfl
  have hdiv : ((f0 / x0 ^ m : E) : F) = (f0 : F) / (x0 : F) ^ m := by
    rw [IntermediateField.coe_div, IntermediateField.coe_pow]
  constructor
  · intro h W
    obtain ⟨P, rfl⟩ := VBelowMap.zP_surjective hE hF E.val W
    obtain ⟨h1, h2⟩ := h P
    refine ⟨fun hx => (hm P f0).2 (h1 ((hm P x0).1 hx)), fun hx => ?_⟩
    rw [hm, hdiv]
    exact h2 (fun h' => hx ((hm P x0).2 h'))
  · intro h P
    obtain ⟨h1, h2⟩ := h (VBelowMap.placeBelowAlongEmbedding hE hF E.val P)
    refine ⟨fun hx => (hm P f0).1 (h1 ((hm P x0).2 hx)), fun hx => ?_⟩
    rw [← hdiv]
    exact (hm P _).1 (h2 (fun h' => hx ((hm P x0).1 h')))

end G
end PadicSections
