import Gln.AnabelianGeometry.CoveringTowers.Forms.DeRhamStatement
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Abelian

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

theorem deRhamCriterion_of (item : ArithmeticGeometry.Field.AbelianVarieties) (h14 : AbelianCuspForms.WeightsZeroOneIffAbelianVarieties) :
    DeRhamCriterion := by
  intro L _ _ p n _ ι ρ
  have localLanglands : LocalCorrespondence.LLC := item.1.1.1.2.1
  obtain ⟨a, ε, c, datum⟩ := localLanglands.2.2.1
  have key (m : ℕ) := ((item.2.2 a ε c datum L).2.2.2 h14.2).2.2 p m ι
  refine (AnabelianReciprocityLaw.Galois.abelianIffWeil h14.1 L p n (AnabelianReciprocityLaw.Galois.extend ρ)).1.symm.trans ⟨?_, ?_⟩
  · rintro ⟨r, P, m, d, t, ht, h⟩
    refine ⟨r, m, t, fun i => ⟨(ht i).2.1, ?_⟩, h⟩
    obtain ⟨h₁, h₂, h₃⟩ := (key _ (t i) (ht i).2.1).1 ⟨P i, d i, ht i⟩
    exact ⟨h₁, h₂, h₃⟩
  · rintro ⟨r, m, t, ht, h⟩
    choose P d hP using fun i =>
      (key _ (t i) (ht i).1).2 ⟨(ht i).2.geometric, (ht i).2.pure, (ht i).2.weights⟩
    exact ⟨r, P, m, d, t, hP, h⟩

end MainClauses.AnabelianReciprocity.Tower
