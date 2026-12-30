import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.Defs
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.GraphPlacesConjugate
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.ConstantPlacesConjugate
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.PlaceOverGraph
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.PlaceOverConstantPoint
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.IndependencePreserved
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.TowerResidueField
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.TranscendentalShift

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem tower_places_of_linearDisjoint (hIoD : EmbeddedLayerLinearlyDisjoint) : TowerPlacesOverPoints := by
  intro k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l hB hAA halg hl hl0 S hS io hio
  have : IsAlgClosed k := hB.1
  have hG : IsGalois F (twT A F AA l (ConstantAndGenericPlaces k L A F S)) := tower_isGalois A F AA l _
  let α : A →+* twT A F AA l (ConstantAndGenericPlaces k L A F S) :=
    (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S))).comp (algebraMap A F)
  let κ : k →+* twT k L A l S := (algebraMap L (twT k L A l S)).comp (algebraMap k L)
  have hκ : ∀ c, α (algebraMap k A c) = io (κ c) := fun c => by
    simp only [α, κ, RingHom.comp_apply, hB.2.2.2.2.1, hio]
  have hD := linearIndependent_over_tower_image hB hAA halg hIoD (twT k L A l S) (twT A F AA l (ConstantAndGenericPlaces k L A F S)) io hio
  refine ⟨fun xi hxi => ⟨?_, fun W W' hW hW' => congruent_tower_places_conjugate hB hAA io hio xi W W' hW hW'⟩,
    fun V => ⟨?_, fun W W' hWV hWV' => ?_⟩⟩
  · obtain ⟨B, hBA, hBy⟩ := exists_valuationSubring_sub_lt_one (α := α) (io := io) (xi := xi) κ hκ hxi hD
    have hne : B ≠ ⊤ := by
      rintro rfl
      obtain ⟨x0, hx0, -⟩ := hB.2.1.2.1
      have h := hBy (algebraMap L _ x0)
      rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at h
      rcases h with h | h
      · rw [sub_eq_zero, hio] at h
        have h2 : algebraMap L F x0 - algebraMap A F (xi (algebraMap L _ x0)) = 0 := by
          rw [sub_eq_zero]
          exact (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S))).injective h
        have := eval_sub_const_ne_zero_of_transcendental hB hx0 (xi (algebraMap L _ x0)) Polynomial.X Polynomial.X_ne_zero
        rw [Polynomial.eval₂_X] at this
        exact this h2
      · exact h (ValuationSubring.mem_top _)
    exact ⟨⟨B, hne, hBA⟩, hBy⟩
  · have hres : ∀ v ∈ V.1, ∃ c : k, V.1.valuation (v - κ c) < 1 := fun v hv =>
      tower_place_residueField_eq_const hB.2.1 V hv
    obtain ⟨B, hBA, hBV⟩ := exists_valuationSubring_const_mem_comap_eq (α := α) (io := io) (V := V.1) hκ (fun c => V.2.2 c) hD hres
    have hne : B ≠ ⊤ := by
      rintro rfl
      apply V.2.1
      rw [← hBV]
      rfl
    exact ⟨⟨B, hne, hBA⟩, hBV⟩
  · exact places_over_constant_point_conjugate hB.2.2.2.2.2.2 hB.2.2.2.2.1 io hio V.1
      (fun v hv => tower_place_residueField_eq_const hB.2.1 V hv) W.1 W'.1 (fun a => W.2.2 a) (fun a => W'.2.2 a)
      hWV hWV'

end G
end PadicSections
