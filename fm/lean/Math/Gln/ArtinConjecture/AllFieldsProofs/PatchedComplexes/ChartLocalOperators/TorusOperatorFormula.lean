import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartLocalOperators.Basic
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartTorusWellDefined.SymmetricFunctions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.ChartLocalHeckeOperators
open CategoryTheory _root_.ArtinAllFields.EF.Sh _root_.ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] {K R ι : Type} [Fintype ι] [Field K] [NumberField K] [CommRing R]
  {g : ι → Gen K} {η : ι → Polynomial R} {I : Ideal R}

theorem chartT_hom (h : IsChart p g η I) (j : ι) (i : Fin N) (x : perm R (iwQ p N g)) :
    (chartT p N g η j i).hom (Submodule.Quotient.mk x) = Submodule.Quotient.mk
      (∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard (i + 1),
        (hk N R (iwQ p N g) (diag fun k => if k ∈ s then (g j).ϖ else 1)).hom x) :=
  ArtinAllFieldsProofs.SymmetricTorusOperators.chartT_mk h j i x

end ArtinAllFieldsProofs.ChartLocalHeckeOperators
