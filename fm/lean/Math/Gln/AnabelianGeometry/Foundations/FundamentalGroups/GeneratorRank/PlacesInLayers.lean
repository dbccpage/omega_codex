import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.LayerExtension
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerLayer

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem towerraStepD_key {S : Set (HPlace k L)} {R H : Subgroup (towerGaloisGroup₂ k L A l S)} (hle : H ≤ R)
    (W : ValuationSubring (layerField H)) :
    letI := layerFieldInclusionAlgebra hle
    (show ValuationSubring (towerLayerField H) from W).comap (algebraMap L (towerLayerField H)) =
      (W.comap (algebraMap (towerLayerField R) (layerField H))).comap (algebraMap L (towerLayerField R)) := by
  letI := layerFieldInclusionAlgebra hle
  ext x; exact Iff.rfl

theorem places_over_places_of_le {S : Set (HPlace k L)} {R H : Subgroup (towerGaloisGroup₂ k L A l S)} (hle : H ≤ R)
    (hfin : (letI := layerConstantAlgebra R; layerPlaces₂ R).Finite) :
    letI := layerFieldInclusionAlgebra hle
    letI := layerFieldConstAlgebra H
    letI := layerConstantAlgebra R
    letI := layerConstantAlgebra H
    ∀ W : HPlace k (layerField H), twOverS k (towerLayerField R) hfin.toFinset (layerField H) W.1 ↔
      (show HPlace k (towerLayerField H) from W) ∈ layerPlaces₂ H := by
  letI := layerFieldInclusionAlgebra hle
  letI := layerFieldConstAlgebra H
  letI := layerConstantAlgebra R
  letI := layerConstantAlgebra H
  intro W
  constructor
  · rintro ⟨V, hV, hW⟩
    obtain ⟨V₀, hV₀, hc⟩ := (Set.Finite.mem_toFinset hfin).1 hV
    refine ⟨V₀, hV₀, ?_⟩
    rw [towerraStepD_key hle W.1, hW]
    exact hc
  · rintro ⟨V₀, hV₀, hc⟩
    rw [towerraStepD_key hle W.1] at hc
    have hk : ∀ c : k, algebraMap (towerLayerField R) (layerField H) (algebraMap k (towerLayerField R) c) ∈ W.1 :=
      fun c => W.2.1 c
    have hne : W.1.comap (algebraMap (towerLayerField R) (layerField H)) ≠ ⊤ := by
      intro h
      apply V₀.2.2
      rw [← hc, h]
      ext x; simp
    refine ⟨⟨_, hk, hne⟩, (Set.Finite.mem_toFinset hfin).2 ⟨V₀, hV₀, hc⟩, rfl⟩

end G
end PadicSections

end
