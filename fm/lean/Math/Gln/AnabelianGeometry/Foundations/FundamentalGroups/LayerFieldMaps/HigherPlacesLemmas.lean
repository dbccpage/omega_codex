import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerFieldMaps.HigherPlacesReduction

noncomputable section

namespace PadicSections
namespace G

open B

theorem placesConstantsChange_holds : PlacesConstantsChange := by
  intro K₁ K₂ F _ _ _ _ _ h
  have key : ∀ V : ValuationSubring F,
      (∀ c : K₁, algebraMap K₁ F c ∈ V) ↔ (∀ c : K₂, algebraMap K₂ F c ∈ V) := by
    intro V
    constructor
    · intro hV c
      have hc : algebraMap K₂ F c ∈ Set.range (algebraMap K₁ F) := by rw [h]; exact ⟨c, rfl⟩
      obtain ⟨c', hc'⟩ := hc
      rw [← hc']
      exact hV c'
    · intro hV c
      have hc : algebraMap K₁ F c ∈ Set.range (algebraMap K₂ F) := by rw [← h]; exact ⟨c, rfl⟩
      obtain ⟨c', hc'⟩ := hc
      rw [← hc']
      exact hV c'
  exact ⟨⟨fun V => ⟨V.1, (key V.1).1 V.2.1, V.2.2⟩, fun V => ⟨V.1, (key V.1).2 V.2.1, V.2.2⟩,
    fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩

theorem principalDivisorConstantsChange_holds : PrincipalDivisorConstantsChange := by
  intro K₁ K₂ F _ _ _ _ _ τ hτ D
  have hpush : ∀ V, DivisorPushforward τ D (τ V) = D V := by
    intro V
    simp only [DivisorPushforward, Finsupp.mapDomain.addMonoidHom_apply]
    exact Finsupp.mapDomain_apply_of_injective τ.injective D V
  have hdiv : ∀ f, IsDivOf K₁ F f D ↔ IsDivOf K₂ F f (DivisorPushforward τ D) := by
    intro f
    constructor
    · intro hD V t ht
      obtain ⟨V0, rfl⟩ := τ.surjective V
      have ht' : IsUnif V0 t := by
        unfold IsUnif at ht ⊢
        rw [hτ V0] at ht
        exact ht
      rw [hτ V0, hpush]
      exact hD V0 t ht'
    · intro hD V t ht
      have ht' : IsUnif (τ V) t := by
        unfold IsUnif at ht ⊢
        rw [hτ V]
        exact ht
      have := hD (τ V) t ht'
      rw [hτ V, hpush] at this
      exact this
  exact ⟨fun ⟨f, hf, hD⟩ => ⟨f, hf, (hdiv f).1 hD⟩, fun ⟨f, hf, hD⟩ => ⟨f, hf, (hdiv f).2 hD⟩⟩

theorem layerConstantsSameRange_holds : LayerConstantsSameRange := by
  intro k L A _ _ _ _ _ l H S hSH
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨a, ha⟩ := RingHom.mem_fieldRange.1 c.2
    refine ⟨⟨_, RingHom.mem_fieldRange.2 ⟨a, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    show (algebraMap L (fixedLayer S) (algebraMap k L a) : maximalProLExtension k L A l) =
      ((c : fixedLayer H) : maximalProLExtension k L A l)
    rw [← ha]
    rfl
  · rintro ⟨d, rfl⟩
    obtain ⟨a, ha⟩ := RingHom.mem_fieldRange.1 d.2
    refine ⟨⟨_, RingHom.mem_fieldRange.2 ⟨a, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    show (algebraMap L (fixedLayer H) (algebraMap k L a) : maximalProLExtension k L A l) =
      ((d : fixedLayer S) : maximalProLExtension k L A l)
    rw [← ha]
    rfl

end G
end PadicSections

end
