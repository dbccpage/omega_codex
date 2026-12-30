import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Uniformiser
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.KummerTower
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Connection.UnbrokenSameClass
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.KisinComponent.Main
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.DistinctHodgeWeights
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.FieldLemmas
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AuxiliaryFieldConstruction.RootsOfUnity
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AuxiliaryFieldConstruction.Density
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.AuxiliaryFieldChoice
variable {p : ℕ} [Fact p.Prime]

theorem plainPotentiallyDiagonalisable_holds (C : Const p) (w : ℕ) : PlainPotentiallyDiagonalisable C w := by
  intro 𝒦 V V' hK hV hV' lV lV'
  obtain ⟨π, x, hπ, hx⟩ := exists_unif 𝒦 hK
  have h5 : CompatibleRootsHypotheses 𝒦 π x := ⟨Or.inr hπ, hx, kummer 𝒦 hK π hπ x hx⟩
  obtain ⟨M, hM, hE, hU⟩ := exists_plainTower_containsPrimeToPRoots 𝒦 π x h5
  have hD := dense5 𝒦 π x h5 M hM hE
  exact bridge 𝒦 π x M hK hM (hodge C w) (hodge_inj C w) V V' hV.crys hV'.crys lV lV'
    (core C w 𝒦 π x M hK hπ h5 hM hU hD V V' hV hV' lV lV')

end ArtinAllFieldsProofs.PotentialDiagonalisability
