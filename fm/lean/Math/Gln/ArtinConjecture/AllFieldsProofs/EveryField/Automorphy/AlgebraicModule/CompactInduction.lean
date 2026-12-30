import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.AlgebraicModule.Statements
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.Places
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.AlgebraicModule
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An CategoryTheory MonoidalCategory
open ArtinSoluble ArtinSoluble.L

theorem algebraicModuleOfActionAndRep_holds : AlgebraicModuleOfActionAndRep := fun _ hrep p _ D 𝔫 V S δ ρ L hL 𝒱' j => by
  obtain ⟨sm, free⟩ := hrep p D 𝔫 V S δ ρ L hL 𝒱' j
  have := free
  exact Sh.IsCompactOpenSubgroupAt.isMod V.toPlaces.isCompactOpenSubgroupAt_J sm


end ArtinAllFieldsProofs.EfAuto.AlgebraicModule
