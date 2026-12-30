import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.Steps

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Motives

variable {p : ℕ} [Fact p.Prime] (parts : EigenspacesAreParts p) (change : ChangeOfEmbedding p)
include parts change

theorem curveMembersAreParts_of (prym : CurveMembersAreEigenspaces p) : CurveMembersAreParts p := by
  intro g P _ _ _ _ _ _ C t j hP hg ht h1 hr
  have := Module.nontrivial_of_finrank_pos hr
  obtain ⟨κ, hκ⟩ := change j _ _ (fun σ => memberAction t (C.aut σ)) C.constants.finite_toSet
  obtain ⟨A, hA⟩ := prym g P _ κ C t hP hg ht h1
  obtain ⟨B, hB⟩ := parts _ κ _ _ _ C.constants.finite_toSet A
  exact (hκ B).imp fun _ h => h (hB hA)

theorem globalMembersAreParts_of (abelian : GlobalMembersAreAbelian p)
    (uniformisation : Uniformisation p) (eigenspaces : SubquotientsAreEigenspaces p) :
    GlobalMembersAreParts p := by
  intro g P _ _ _ _ _ _ K _ _ X m ι Ψ t j hP hm hΨ ht hr hi
  have := Module.nontrivial_of_finrank_pos (zero_lt_one.trans hr)
  obtain ⟨κ, hκ⟩ := change j _ _ (fun σ => memberAction t (Ψ σ)) Set.finite_empty
  obtain ⟨A⟩ := eigenspaces _ κ _ _ hi
    (uniformisation _ κ _ _ (abelian g P K X m ι Ψ t hP hm hΨ ht hr hi))
  obtain ⟨B, -⟩ := parts _ κ _ _ _ Set.finite_empty A
  exact (hκ B).nonempty

end MainClauses.AnabelianReciprocity.ProP.Motives
