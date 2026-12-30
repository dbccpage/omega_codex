import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.GaloisStableLevels
set_option autoImplicit false
open scoped Classical
namespace ArtinGalois.Fam

theorem lowDegreeCohomologyOfComparison_holds : ArtinGalois.Fam.LowDegreeCohomologyOfComparison := by
  intro h1 h2 B D c W0 C hN hS hC n χ f φ hμ hm hL hcu hsp hev
  obtain ⟨πU, hπ, c0, h1⟩ := h1 B D c W0 C hN hS hC n χ f φ hμ hm hL hcu hsp hev
  obtain ⟨c1, h2⟩ := h2 B D c W0 hN hS n χ f φ hμ hm hL hcu hsp hev πU hπ
  obtain ⟨o, hform, hnot⟩ := h2 (c0 + c1) (by omega)
  have key : ∀ i, i ≤ D.β → C.dimH2 (f.comp (evN n)) i = Module.finrank (DworkFamily.St.Ql B.p) (UnitPartEigenspace o i) :=
    h1 (c0 + c1) (by omega) o
  exact ⟨fun h => ⟨fun i hi => (key i hi.le).trans ((hform h).1 i hi),
      fun d hd => (key D.β le_rfl).trans ((hform h).2 d hd)⟩,
    fun h i hi => (key i hi).trans (hnot h i hi)⟩

end ArtinGalois.Fam
