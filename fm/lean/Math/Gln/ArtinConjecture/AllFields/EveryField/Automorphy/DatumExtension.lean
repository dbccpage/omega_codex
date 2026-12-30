import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.EigenvarietyDefs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.RealTowers
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SplitExtension.Basic
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinSoluble ArtinSoluble.L Gal
open RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {T T' : Finset ℕ} {F' : LimitField p}

theorem Fits.extend {𝒦 V r} (f : Fits D 𝒦 V r) (G : Guards D T T') (h : D.IsExt F') (s : Steps T T' D.F F') : Fits (D.extend h) 𝒦 V r :=
  ArtinAllFieldsProofs.SplitExtensionConditions.extend f G h s

end ArtinAllFields.EF.EveryFieldAutomorphy
