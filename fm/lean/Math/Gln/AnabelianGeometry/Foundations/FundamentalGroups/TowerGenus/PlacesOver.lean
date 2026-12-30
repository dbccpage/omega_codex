import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGenus.LayerGenerator
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerLayer

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem ptTwBigD_comp {S : Set (HPlace k L)} {R H : Subgroup (towerGaloisGroup₂ k L A l S)} (hle : H ≤ R) :
    letI := layerFieldInclusionAlgebra hle
    letI := layerFieldBaseAlgebra H
    (algebraMap (towerLayerField R) (layerField H)).comp (algebraMap L (towerLayerField R)) = algebraMap L (layerField H) := by
  letI := layerFieldInclusionAlgebra hle
  letI := layerFieldBaseAlgebra H
  ext x; rfl

theorem ptTwBigD_over {S : Set (HPlace k L)} {R H : Subgroup (towerGaloisGroup₂ k L A l S)} (hle : H ≤ R) :
    letI := layerFieldInclusionAlgebra hle
    letI := layerFieldConstAlgebra H
    letI := layerConstantAlgebra R
    letI := layerConstantAlgebra H
    ∀ (S' : Finset (HPlace k (towerLayerField R))), (∀ V, V ∈ S' ↔ V ∈ layerPlaces₂ R) → ∀ W : HPlace k (layerField H),
      twOverS k (towerLayerField R) S' (layerField H) W.1 ↔ (show HPlace k (towerLayerField H) from W) ∈ layerPlaces₂ H := by
  letI := layerFieldInclusionAlgebra hle
  letI := layerFieldConstAlgebra H
  letI := layerConstantAlgebra R
  letI := layerConstantAlgebra H
  letI := layerFieldBaseAlgebra H
  intro S' hS'
  have hc := ptTwBigD_comp hle
  have key : ∀ W : ValuationSubring (layerField H),
      (W.comap (algebraMap (towerLayerField R) (layerField H))).comap (algebraMap L (towerLayerField R)) =
        W.comap (algebraMap L (layerField H)) := by
    intro W
    rw [ValuationSubring.comap_comap, hc]
  intro W
  constructor
  · rintro ⟨V, hV, e⟩
    obtain ⟨V₀, hV₀, e₀⟩ := (hS' V).1 hV
    refine ⟨V₀, hV₀, ?_⟩
    have := key W.1
    rw [e] at this
    exact this.symm.trans e₀
  · rintro ⟨V₀, hV₀, e₀⟩
    have e₀' : W.1.comap (algebraMap L (layerField H)) = V₀.1 := e₀
    have hk : ∀ c : k, algebraMap k (towerLayerField R) c ∈ W.1.comap (algebraMap (towerLayerField R) (layerField H)) :=
      fun c => W.2.1 c
    have hne : W.1.comap (algebraMap (towerLayerField R) (layerField H)) ≠ ⊤ := by
      intro htop
      apply V₀.2.2
      rw [← e₀', ← key, htop]
      ext x; simp [ValuationSubring.mem_comap]
    let V : HPlace k (towerLayerField R) := ⟨W.1.comap (algebraMap (towerLayerField R) (layerField H)), hk, hne⟩
    refine ⟨V, (hS' V).2 ⟨V₀, hV₀, ?_⟩, rfl⟩
    show (W.1.comap (algebraMap (towerLayerField R) (layerField H))).comap (algebraMap L (towerLayerField R)) = V₀.1
    rw [key]; exact e₀'

end G
end PadicSections

end
