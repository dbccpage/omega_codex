import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.UniquenessStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.FrattiniImage
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G
namespace RestrictionFrattini

open B FrattiniFrame TowerRestriction RestrictionUniqueTrans

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

theorem res_isRes (h1 : RestrictionExistsSurjective) (l : ℕ) {S₀ S₁ : Set (HPlace k L)} (hR : TowerRestrictionHypotheses k L A l)
    (hsub : S₀ ⊆ S₁) : ∀ si, IsRes l si ((res l S₀ S₁ : towerGaloisGroup₂ k L A l S₁ →* towerGaloisGroup₂ k L A l S₀) si) := by
  have hex : ∃ f : towerGaloisGroup₂ k L A l S₁ →* towerGaloisGroup₂ k L A l S₀, ∀ si, IsRes l si (f si) := by
    obtain ⟨f, hf, -, -⟩ := h1 k L A l S₀ S₁ hR hsub
    exact ⟨f, hf⟩
  unfold res
  rw [dif_pos hex]
  exact hex.choose_spec

theorem res_cont_surj (h1 : RestrictionExistsSurjective) (h7 : RestrictionUnique) (l : ℕ) {S₀ S₁ : Set (HPlace k L)}
    (hR : TowerRestrictionHypotheses k L A l) (hsub : S₀ ⊆ S₁) :
    Continuous (res l S₀ S₁ : towerGaloisGroup₂ k L A l S₁ →* towerGaloisGroup₂ k L A l S₀) ∧
      Function.Surjective (res l S₀ S₁ : towerGaloisGroup₂ k L A l S₁ →* towerGaloisGroup₂ k L A l S₀) := by
  obtain ⟨f, hf, hc, hs⟩ := h1 k L A l S₀ S₁ hR hsub
  have he := h7 k L A l S₀ S₁ hR hsub _ f (res_isRes h1 l hR hsub) hf
  rw [he]
  exact ⟨hc, hs⟩

theorem frattiniSeries_map_res_eq (h1 : RestrictionExistsSurjective) (h7 : RestrictionUnique) (l : ℕ) {S₀ S₁ : Set (HPlace k L)}
    (hR : TowerRestrictionHypotheses k L A l) (hsub : S₀ ⊆ S₁) (J : ℕ) :
    (frattiniSeries₂ (towerGaloisGroup₂ k L A l S₁) l J).map (res l S₀ S₁ : towerGaloisGroup₂ k L A l S₁ →* towerGaloisGroup₂ k L A l S₀) =
      frattiniSeries₂ (towerGaloisGroup₂ k L A l S₀) l J := by
  have : Algebra.IsAlgebraic L A := hR.2.2.2.1
  have : IsGalois L (twT k L A l S₁) := isGalois_proLTower k L A l S₁
  have : Algebra.IsIntegral L (twT k L A l S₀) := inferInstance
  have : T2Space (towerGaloisGroup₂ k L A l S₀) := krullTopology_t2
  obtain ⟨hc, hs⟩ := res_cont_surj h1 h7 l hR hsub
  exact FrattiniImageProof.frattiniSeriesImage_holds _ _ _ hc hs l J

theorem res_trans (h1 : RestrictionExistsSurjective) (h7 : RestrictionUnique) (h8 : RestrictionCompose) (l : ℕ)
    {S₀ S₁ S₂ : Set (HPlace k L)} (hR : TowerRestrictionHypotheses k L A l) (h01 : S₀ ⊆ S₁) (h12 : S₁ ⊆ S₂) :
    (res l S₀ S₁ : towerGaloisGroup₂ k L A l S₁ →* towerGaloisGroup₂ k L A l S₀).comp
      (res l S₁ S₂ : towerGaloisGroup₂ k L A l S₂ →* towerGaloisGroup₂ k L A l S₁) =
      (res l S₀ S₂ : towerGaloisGroup₂ k L A l S₂ →* towerGaloisGroup₂ k L A l S₀) :=
  h7 k L A l S₀ S₂ hR (h01.trans h12) _ _
    (fun si => h8 k L A l S₀ S₁ S₂ hR h01 h12 si _ _ (res_isRes h1 l hR h12 si)
      (res_isRes h1 l hR h01 _))
    (res_isRes h1 l hR (h01.trans h12))

end RestrictionFrattini
end G
end PadicSections
