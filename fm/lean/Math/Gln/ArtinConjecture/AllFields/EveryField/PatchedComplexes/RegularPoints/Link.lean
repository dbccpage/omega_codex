import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.Links
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.CoefficientExtension.Main
noncomputable section
namespace ArtinAllFields.EF.Sh.RegularPoints
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev}
open BaseChange₃

theorem far_link {𝔭 : Ideal S.Λ} (lev : D.IsLevel A.set S) (hS : S.Large) (h𝔭 : BaseChange₃.IsSimple S 𝔭) (h : S.zeta' ∈ 𝔭)
    (free : ∀ w ∈ A.set, ¬ S.Collides 𝔭 w) : ∀ᶠ T in high A, ∀ l : S ≤ T, T.IsLink (𝔭.comap (down l)) :=
  ArtinAllFieldsProofs.ClassCombinationCoefficients.far_link lev hS h𝔭 h free

end ArtinAllFields.EF.Sh.RegularPoints
