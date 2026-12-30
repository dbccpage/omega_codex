import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TripodGroup.GeometricGroupStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Nonempty
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedElements.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedElements.DualCharacters
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.TrivialCenter
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.Profinite

noncomputable section

namespace PadicSections
namespace G

open NrLE

theorem tripod_geometric_group : TripodGeometricGroup := by
  intro l hl _ K _ _
  have tg : IsTopologicalGroup (Fin0.TripodPairGroup K l) := HR.isTopologicalGroup_towerAutPairGroup l _
  obtain ⟨hcpt, ht2, htd, c, S, hH⟩ := genusZero_nonempty_holds l hl K
  have hpiC : Continuous (Fin0.Tpi K l) := hH.1
  have : T2Space (HE.GK K) := krullTopology_t2
  have hF : IsClosed ((Fin0.Tpi K l).ker : Set (Fin0.TripodPairGroup K l)) := by
    show IsClosed ((Fin0.Tpi K l) ⁻¹' {1})
    exact isClosed_singleton.preimage hpiC
  have hFc : CompactSpace (Fin0.Tpi K l).ker := isCompact_iff_compactSpace.mp hF.isCompact
  have hty := hH.2.2.2.2.2.2.1
  have : Fact l.Prime := ⟨hl⟩
  have hT : TypeZeroMarkedProperties := typeZeroMarkedProperties_of_inertiaDualCharacters MarkedDualCharacters.inertiaDualCharacters_holds
  obtain ⟨ch, hD⟩ := hT l 3 le_rfl (Fin0.TripodPairGroup K l) (Fin0.Tpi K l).ker hF c hty
  refine ⟨tg, hFc, inferInstance, ?_, ?_, ?_⟩
  · intro _
    exact ⟨hD.2.2.2.2.1, hD.2.2.2.2.2.2.1⟩
  · intro z hz
    exact of_tyL hT l 3 hl le_rfl (Fin0.TripodPairGroup K l) (Fin0.Tpi K l).ker hF c hty z hz
  · have h1 : Continuous (fun q : Fin0.TripodPairGroup K l × (Fin0.Tpi K l).ker => q.1) := continuous_fst
    have h2 : Continuous (fun q : Fin0.TripodPairGroup K l × (Fin0.Tpi K l).ker => ((q.2 : (Fin0.Tpi K l).ker) : Fin0.TripodPairGroup K l)) :=
      continuous_subtype_val.comp continuous_snd
    have h3 : Continuous (fun q : Fin0.TripodPairGroup K l × (Fin0.Tpi K l).ker => q.1⁻¹) := h1.inv
    exact (h1.mul h2).mul h3

end G
end PadicSections
