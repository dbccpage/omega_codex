import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorClass.ClassUniqueness
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.DegreeClause

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem thetaPullback_class_of_finite_of_degree (hH : ThetaZeroPlacesFinite) (hdeg : ThetaPullbackDegreeClause) : Ktb := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC h T hT π hπ a D hK
  refine ⟨hdeg p K k Ω hp hU C hC h T hT π hπ a D hK, fun D' => ⟨fun hK' => ?_, fun hP => ?_⟩⟩
  · exact sub_mem_prin_of_hasThetaPullbackDatum hH p K k Ω hp hU C hC h T hT π hπ a D D' hK hK'
  · exact hasThetaPullbackDatum_of_sub_mem_prin p K k Ω hp hU C hC T π a D D' hK hP

end PadicSections.G.Mv
