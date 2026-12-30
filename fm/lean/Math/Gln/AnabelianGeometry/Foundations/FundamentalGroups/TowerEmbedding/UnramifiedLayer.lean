import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.CompositumGalois
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.CompositumDegree
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.CompositumUnramified
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.LinearDisjointnessVariant

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V IntermediateField

theorem embeddedLayerUnramified_of_rankOne (hSet : RankOneOverPlace) (hC : ConstantReductionRankOne) : EmbeddedLayerUnramified := by
  intro k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l hB hAA hAlg hl hlk S hS E hfd hgal ha hE ι hι
  obtain ⟨a, ha⟩ := ha
  have : IsAlgClosed AA := hAA
  let _ : Algebra L AA := ((algebraMap F AA).comp (algebraMap L F)).toAlgebra
  have : IsScalarTower L F AA := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let ιa : E →ₐ[L] AA := { ι with commutes' := hι }
  obtain ⟨hfd', hgal'⟩ := isGalois_adjoin_range_embedding (F := F) ιa
  have hli := linearIndependent_map_of_isSeparable hSet hC hB E ι hι _ (Module.finBasis L E)
    (Module.finBasis L E).linearIndependent
  have hrank := finrank_adjoin_range_embedding_eq ιa hfd' hli
  exact ⟨hfd', hgal', ⟨a, hrank.trans ha⟩, unramifiedOff_adjoin_range_embedding (k := k) (F := F) (AA := AA) hB.2.2.2.2.1 S E hE ιa⟩

end G
end PadicSections
