import Gln.ArtinConjecture.GaloisFields.Statements.LocalParameters.DualRoots
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.ConjDualFormExistence
open DworkFamily.St

def ConjDualFormExists : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (π : ArtinGalois.PW.Form k), ∃ g : ArtinGalois.PW.NormalizedSphericalForm k, ∀ᶠ w in Filter.cofinite, ∀ m, 0 < m → ArtinGalois.Pair.cuspFormDatum g.1 w m = star (ArtinGalois.Pair.cuspFormDatum π.out.1 (ArtinGalois.PW.conjOf w) m)

def StarLocB2 : Prop := ConjDualFormExists → ArtinGalois.AutomorphicHeckeAnalysis.DualRootsConditional.StarLocB
end ArtinGalois.AutomorphicHeckeAnalysis.ConjDualFormExistence
