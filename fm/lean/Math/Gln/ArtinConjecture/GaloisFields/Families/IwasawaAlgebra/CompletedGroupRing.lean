import Mathlib
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam
abbrev CompletedGroupAlgebra (O : Type) [CommRing O] (_I : Ideal O) (G : Type) [CommGroup G] [TopologicalSpace G] : Type := ArtinSoluble.Iwasawa O G
abbrev gl {O : Type} [CommRing O] {I : Ideal O} {G : Type} [CommGroup G] [TopologicalSpace G] (g : G) : CompletedGroupAlgebra O I G :=
  ArtinSoluble.Iwasawa.of O g
end ArtinGalois.Fam
