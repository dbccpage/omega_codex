import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.GeneratorLift

noncomputable section

namespace PadicSections
namespace G
namespace CanonicalGeneratorLifting

open B FrattiniFrame TowerRestriction TowerInclusionValuation CanonicalGeneratorUniqueness CanonicalGeneratorLift

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S₀ S₁ : Set (HPlace k L)}

theorem up (hb : twBase k L A l) (hsub : S₀ ⊆ S₁) (h : twT k L A l S₀ ≤ twT k L A l S₁)
    (f : towerGaloisGroup₂ k L A l S₁ →* towerGaloisGroup₂ k L A l S₀) (hst : ∀ si y, inc h (f si y) = si (inc h y))
    (W₁ : towerPlace k L A l S₁) (W₀ : towerPlace k L A l S₀) (hA : Above k L A l W₁ W₀) {b : ℕ} {ze : k}
    (hze : IsPrimitiveRoot ze (l ^ b)) (ta : towerGaloisGroup₂ k L A l S₀) (hta : IsCanonicalGeneratorAtLevel l b ze W₀ ta) :
    ∃ si, IsCanonicalGeneratorAtLevel l b ze W₁ si ∧ f si = ta := by
  obtain ⟨hk0, hL, -, -, hl, hlk⟩ := id hb
  haveI := hk0
  obtain ⟨z, hz, hzb⟩ := UniformizerRootLayer.roots hl hlk hze
  obtain ⟨⟨c₁, hc₁, -⟩, -⟩ := canonical_inertia_generators k L A l S₁ hb z hz W₁
  have hcan0 : twCan z W₀ (f c₁) := can_down h W₁ W₀ hA c₁ (f c₁) (hst c₁) hc₁
  have huniq := (canonical_inertia_generators k L A l S₀ hb z hz W₀).1
  have hV0 := UniformizerRootLayer.below_eq hb W₀
  have hV1 : W₁.1.comap (algebraMap L _) = (UniformizerRootLayer.below hb W₀).1 :=
    (below_eq h W₁ W₀ hA).trans hV0
  obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base k L hL).2.1 (UniformizerRootLayer.below hb W₀)
  have hze0 : ze ≠ 0 := hze.ne_zero (pow_ne_zero b hl.ne_zero)
  by_cases hρ : ∃ ρ : twT k L A l S₀, ρ ≠ 0 ∧
      W₀.1.valuation ρ ^ (l ^ b) = W₀.1.valuation (algebraMap L _ t)
  · obtain ⟨ρ, hρ0, hρv⟩ := hρ
    exact lift hb hsub h f hst W₁ W₀ hA hze0 hV0 hV1 ht hta ρ hρ0 hρv
  · refine ⟨c₁, ?_, (canonical_generator_eq_of_no_root hb W₀ hz hzb hcan0 huniq hV0 ht hta hρ).symm⟩
    have := isCanonicalGeneratorAtLevel_of_canonical hc₁ b
    rwa [hzb] at this

theorem canLift_holds : CanonicalGeneratorsLift := by
  intro k L A _ _ _ _ _ l b S₀ S₁ x ze hR _ _ hS hze f hf W₁ W₀ hA
  have hb : twBase k L A l := hR
  have hsub : S₀ ⊆ S₁ := by rw [hS]; exact Set.subset_insert x S₀
  have h := (towerMonotoneRestrictionOnto_holds k L A l S₀ S₁ hb hsub).1
  have hst : ∀ si y, inc h (f si y) = si (inc h y) := fun si y =>
    Subtype.ext ((inc_val h _).trans (hf si y (inc h y) (inc_val h y)))
  exact ⟨fun si hsi => down h W₁ W₀ hA si (f si) (hst si) hsi,
    fun ta hta => up hb hsub h f hst W₁ W₀ hA hze ta hta⟩

end CanonicalGeneratorLifting
end G
end PadicSections
