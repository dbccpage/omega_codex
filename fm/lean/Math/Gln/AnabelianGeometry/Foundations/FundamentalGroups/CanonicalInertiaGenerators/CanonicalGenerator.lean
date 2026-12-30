import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionBaseChange.RelationPowers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroup.FrobeniusConjugation

noncomputable section

namespace PadicSections
namespace G

open B HR

theorem frobeniusConjPreservesDeckGroup_holds : FrobeniusConjPreservesDeckGroup := by
  intro k _ l n Q a hk hQ ph h1 h2 s
  have := hk
  exact ⟨frobeniusConjAut ph (FrobeniusRelationPowers.keeps_symm ph Q hQ h1 h2) s,
    frobeniusConjAut_conj ph (FrobeniusRelationPowers.keeps_symm ph Q hQ h1 h2) s⟩

end G
end PadicSections
