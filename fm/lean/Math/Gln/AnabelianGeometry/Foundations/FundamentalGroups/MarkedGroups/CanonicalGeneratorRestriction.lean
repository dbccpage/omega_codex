import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedGroups.NormPropertyRestriction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedGroups.RestrictedValuation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Monotone

noncomputable section

namespace PadicSections
namespace G

open B

namespace CanonicalGeneratorRestriction

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  {E E' : IntermediateField L A}

theorem incl_coe (h : E ≤ E') (y : E) :
    (((IntermediateField.inclusion h).toRingHom y : E') : A) = (y : A) := rfl

theorem can_res (h : E ≤ E') (l : ℕ) (z : ℕ → k) (W' : ValuationSubring E')
    (si : E' ≃ₐ[L] E') (g : E ≃ₐ[L] E)
    (hcan2 : ∀ V : HPlace k L, W'.comap (algebraMap L E') = V.1 → ∀ t : L, IsUnif V t →
      ∀ (a : ℕ) (m : ℤ) (y : E'), y ≠ 0 →
      W'.valuation (y ^ (l ^ a) * algebraMap L E' t ^ (-m)) = 1 →
      W'.valuation (si y / y - algebraMap L E' (algebraMap k L (z a)) ^ m) < 1)
    (hres : ∀ y : E, (IntermediateField.inclusion h).toRingHom (g y) =
      si ((IntermediateField.inclusion h).toRingHom y)) :
    ∀ V : HPlace k L, (W'.comap (IntermediateField.inclusion h).toRingHom).comap
      (algebraMap L E) = V.1 → ∀ t : L, IsUnif V t →
      ∀ (a : ℕ) (m : ℤ) (y : E), y ≠ 0 →
      (W'.comap (IntermediateField.inclusion h).toRingHom).valuation
        (y ^ (l ^ a) * algebraMap L E t ^ (-m)) = 1 →
      (W'.comap (IntermediateField.inclusion h).toRingHom).valuation
        (g y / y - algebraMap L E (algebraMap k L (z a)) ^ m) < 1 := by
  intro V hV t ht a m y hy hv
  set ι := (IntermediateField.inclusion h).toRingHom
  rw [comap_comap_L] at hV
  have hy' : ι y ≠ 0 := (map_ne_zero ι).2 hy
  have hv0 : y ^ (l ^ a) * algebraMap L E t ^ (-m) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hv; exact zero_ne_one hv
  have hv' := (val_one h W' hv0).1 hv
  rw [map_mul, map_pow, map_zpow₀, incl_alg] at hv'
  have key := hcan2 V hV t ht a m (ι y) hy' hv'
  by_cases h0 : g y / y - algebraMap L E (algebraMap k L (z a)) ^ m = 0
  · rw [h0, map_zero]; exact zero_lt_one
  · rw [val_lt h W' h0, map_sub, map_div₀, hres, map_zpow₀, incl_alg]
    exact key

theorem res_gen (h : E ≤ E') [IsGalois L E'] (l : ℕ) (z : ℕ → k) (W' : ValuationSubring E')
    (hW' : W' ≠ ⊤) (hk : ∀ c : k, algebraMap L E' (algebraMap k L c) ∈ W')
    (si : E' ≃ₐ[L] E') (g : E ≃ₐ[L] E) (hst : ∀ a, si a ∈ W' ↔ a ∈ W')
    (hcan2 : ∀ V : HPlace k L, W'.comap (algebraMap L E') = V.1 → ∀ t : L, IsUnif V t →
      ∀ (a : ℕ) (m : ℤ) (y : E'), y ≠ 0 →
      W'.valuation (y ^ (l ^ a) * algebraMap L E' t ^ (-m)) = 1 →
      W'.valuation (si y / y - algebraMap L E' (algebraMap k L (z a)) ^ m) < 1)
    (hres : ∀ (y : E) (y' : E'), (y' : A) = (y : A) → ((g y : E) : A) = ((si y' : E') : A)) :
    ∃ W : ValuationSubring E, W ≠ ⊤ ∧ (∀ c : k, algebraMap L E (algebraMap k L c) ∈ W) ∧
      W.comap (algebraMap L E) = W'.comap (algebraMap L E') ∧ (∀ a, g a ∈ W ↔ a ∈ W) ∧
      ∀ V : HPlace k L, W.comap (algebraMap L E) = V.1 → ∀ t : L, IsUnif V t →
        ∀ (a : ℕ) (m : ℤ) (y : E), y ≠ 0 →
        W.valuation (y ^ (l ^ a) * algebraMap L E t ^ (-m)) = 1 →
        W.valuation (g y / y - algebraMap L E (algebraMap k L (z a)) ^ m) < 1 := by
  have hι : ∀ y, (IntermediateField.inclusion h).toRingHom (g y) =
      si ((IntermediateField.inclusion h).toRingHom y) := fun y =>
    Subtype.ext ((incl_coe h (g y)).trans (hres y _ (incl_coe h y)))
  refine ⟨W'.comap (IntermediateField.inclusion h).toRingHom, comap_ne_top h W' hW',
    fun c => ?_, comap_comap_L h W', fun a => ?_, can_res h l z W' si g hcan2 hι⟩
  · rw [ValuationSubring.mem_comap, incl_alg]; exact hk c
  · rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, hι]; exact hst _

end

end CanonicalGeneratorRestriction

theorem towernoResCan : CanonicalGeneratorRestricts := by
  intro k L A _ _ _ _ _ l S S' hB hSS z hz W' si g hcan hres
  have hle : twT k L A l S ≤ twT k L A l S' := (towerMonotoneRestrictionOnto_holds k L A l S S' hB hSS).1
  have : IsGalois L (twT k L A l S') := isGalois_proLTower k L A l S'
  obtain ⟨W, h1, h2, h3, h4, h5⟩ := CanonicalGeneratorRestriction.res_gen hle l z W'.1 W'.2.1 W'.2.2 si g
    hcan.1 hcan.2 hres
  exact ⟨⟨W, h1, h2⟩, h3, h4, h5⟩

end G
end PadicSections

end
