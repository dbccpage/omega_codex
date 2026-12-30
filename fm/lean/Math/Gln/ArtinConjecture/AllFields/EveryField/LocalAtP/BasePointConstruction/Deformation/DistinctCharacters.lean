import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.FirstDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Deformation.Separation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem character_parameterSeries_ne (a n M : ℕ) {c c' : ℤ_[p]} (hc : c ≠ 0) (hc' : c' ≠ 0) {x y : Fin (n + 1)} (hxy : x ≠ y) :
    chr O c (fv D a n M x : R0 O n) ≠ chr O c' (fv D a n M y : R0 O n) := chr_ne a n M hxy hc hc'

end ArtinAllFieldsProofs.GrowthAtP
