import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.GaussRingExtension

noncomputable section

namespace PadicSections
namespace G

open B

def SubringExtendsInsideExtension : Prop :=
  ∀ (F F' : Type) [Field F] [Field F'] [Algebra F F'] (u W : ValuationSubring F)
    (W' : ValuationSubring F'), u ≤ W → W'.comap (algebraMap F F') = W →
    ∃ u' : ValuationSubring F', u' ≤ W' ∧ u'.comap (algebraMap F F') = u

theorem gaussRingAndPointExtension_of_subringExtends (hB : SubringExtendsInsideExtension) : GaussRingAndPointExtension := by
  intro k₁ F F' _ _ _ _ _ _ _ p O z _ _ _
  refine ⟨fun W hW => ?_, fun u W hW huW huO => ?_⟩
  · obtain ⟨W', hW'⟩ := exists_valuationSubring_comap_algebraMap_eq₂ (F' := F') W
    exact ⟨W', gauss_of_comap_eq O z W W' hW' hW, hW'⟩
  · obtain ⟨W', hW'⟩ := exists_valuationSubring_comap_algebraMap_eq₂ (F' := F') W
    obtain ⟨u', hle, hu'⟩ := hB F F' u W W' huW.le hW'
    refine ⟨u', W', gauss_of_comap_eq O z W W' hW' hW, lt_of_le_of_ne hle ?_, hu',
      comap_algebraMap_eq_of_comap_tower O u u' hu' huO⟩
    rintro rfl
    exact (ne_of_lt huW) (hu'.symm.trans hW')

end G
end PadicSections
