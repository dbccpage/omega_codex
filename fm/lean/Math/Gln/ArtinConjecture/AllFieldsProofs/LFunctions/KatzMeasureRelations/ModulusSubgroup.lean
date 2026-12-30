import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.AllPrimesStatements
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical

namespace ArtinAllFieldsLemmas.ModulusSubgroupMonotone
open ArtinSoluble ArtinSoluble.Z

theorem isFinPl_mono {G G₁ : Subgroup GQ} {S : Set QPlace} (h : G₁ ≤ G) (hS : IsFinitePlaceSet G S) : IsFinitePlaceSet G₁ S :=
  ⟨fun g hg => hS.stable g (h hg), hS.finite⟩

end ArtinAllFieldsLemmas.ModulusSubgroupMonotone

namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z ArtinAllFieldsLemmas.ModulusSubgroupMonotone

theorem headModulusSubAll_holds : ArtinAllFieldsProofs.Z.G.HeadModulusSubAll := by
  unfold ArtinAllFieldsProofs.Z.G.HeadModulusSubAll
  intro p _ B G G₁ S h hm
  exact ⟨isFinPl_mono h hm.finS, isFinPl_mono h hm.finT, hm.P_sub, hm.sub, hm.ConjugatePlaces_subset⟩

end ArtinAllFieldsProofs.Z.G
