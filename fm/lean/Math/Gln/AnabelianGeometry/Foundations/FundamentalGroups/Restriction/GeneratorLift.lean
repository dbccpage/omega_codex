import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.GeneratorUniqueness

noncomputable section

namespace PadicSections
namespace G
namespace CanonicalGeneratorLift

open B FrattiniFrame TowerRestriction TowerInclusionValuation CanonicalGeneratorUniqueness

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S₀ S₁ : Set (HPlace k L)}

theorem lift (hb : twBase k L A l) (hsub : S₀ ⊆ S₁) (h : twT k L A l S₀ ≤ twT k L A l S₁)
    (f : towerGaloisGroup₂ k L A l S₁ →* towerGaloisGroup₂ k L A l S₀) (hst : ∀ si y, inc h (f si y) = si (inc h y))
    (W₁ : towerPlace k L A l S₁) (W₀ : towerPlace k L A l S₀) (hA : Above k L A l W₁ W₀) {b : ℕ} {ze : k}
    (hze0 : ze ≠ 0) {V : HPlace k L} (hV0 : W₀.1.comap (algebraMap L _) = V.1)
    (hV1 : W₁.1.comap (algebraMap L _) = V.1) {t : L} (ht : IsUnif V t)
    {ta : towerGaloisGroup₂ k L A l S₀} (hta : IsCanonicalGeneratorAtLevel l b ze W₀ ta) (ρ : twT k L A l S₀) (hρ0 : ρ ≠ 0)
    (hρv : W₀.1.valuation ρ ^ (l ^ b) = W₀.1.valuation (algebraMap L _ t)) :
    ∃ si, IsCanonicalGeneratorAtLevel l b ze W₁ si ∧ f si = ta := by
  have hl0 : l ≠ 0 := hb.2.2.2.2.1.ne_zero
  unfold IsCanonicalGeneratorAtLevel at hta
  obtain ⟨hta1, hta2⟩ := hta
  obtain ⟨g, hg, hgres⟩ := inertiaRestrictionSurjective_holds k L A l S₀ S₁ hb hsub W₀ W₁ hA ta hta1
  have hfg : f g = ta := by
    refine AlgEquiv.ext fun y => Subtype.ext ?_
    have e1 := congrArg (fun w : twT k L A l S₁ => (w : A)) (hst g y)
    simp only [inc_val] at e1
    rw [e1]
    exact hgres y (inc h y) (inc_val h y)
  refine ⟨g, ?_, hfg⟩
  unfold IsCanonicalGeneratorAtLevel
  refine ⟨hg, fun V' hV' t' ht' m y' hy' hv' => ?_⟩
  have hVV : V' = V := Subtype.ext (hV'.symm.trans hV1)
  have ht'' : IsUnif V t' := hVV ▸ ht'
  have hρ10 : inc h ρ ≠ 0 := fun h0 => hρ0 ((inc h).injective (h0.trans (map_zero _).symm))
  have hvρ1 : W₁.1.valuation (inc h ρ) ≠ 0 := (Valuation.ne_zero_iff _).2 hρ10
  have hρ1 : W₁.1.valuation (algebraMap L _ t) = W₁.1.valuation (inc h ρ) ^ ((l ^ b : ℕ) : ℤ) := by
    have := (valuation_eq_zpow_iff_inclusion h W₁ W₀ hA (algebraMap L _ t) ρ ((l ^ b : ℕ) : ℤ)).1
      (by rw [zpow_natCast]; exact hρv.symm)
    rwa [inc_alg] at this
  have htt : W₁.1.valuation (algebraMap L _ t') = W₁.1.valuation (algebraMap L _ t) :=
    UniformizerRootLayer.unif W₁.1 V hV1 ht'' ht
  have ht0 : W₁.1.valuation (algebraMap L _ t') ≠ 0 := by
    rw [htt, hρ1]; exact zpow_ne_zero _ hvρ1
  have hvy : W₁.1.valuation y' = W₁.1.valuation (inc h ρ) ^ m := by
    apply valueGroup_pow_left_injective (W := W₁.1) (e := l ^ b) (pow_ne_zero _ hl0)
    have hv2 : W₁.1.valuation y' ^ (l ^ b) = W₁.1.valuation (algebraMap L _ t') ^ m := by
      rw [map_mul, map_pow, map_zpow₀, zpow_neg, mul_inv_eq_one₀ (zpow_ne_zero _ ht0)] at hv'
      exact hv'
    rw [hv2, htt, hρ1, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  have hw : inc h (ρ ^ m) = inc h ρ ^ m := map_zpow₀ _ _ _
  have hw0 : inc h (ρ ^ m) ≠ 0 := by rw [hw]; exact zpow_ne_zero _ hρ10
  have hvw : W₁.1.valuation (inc h (ρ ^ m)) = W₁.1.valuation (inc h ρ) ^ m := by
    rw [hw, map_zpow₀]
  have hv0 : W₀.1.valuation ((ρ ^ m) ^ (l ^ b) * algebraMap L _ t' ^ (-m)) = 1 := by
    rw [map_mul, map_pow, map_zpow₀, map_zpow₀, UniformizerRootLayer.unif W₀.1 V hV0 ht'' ht, ← hρv,
      zpow_pow_mul_pow_zpow_neg ((Valuation.ne_zero_iff _).2 hρ0),
      show m * ((l ^ b : ℕ) : ℤ) - ((l ^ b : ℕ) : ℤ) * m = 0 by ring, zpow_zero]
  have h1 := hta2 V hV0 t' ht'' m (ρ ^ m) (zpow_ne_zero _ hρ0) hv0
  rw [lt_iff h W₁ W₀ hA, map_sub, map_div₀,
    map_zpow₀ (inc h) (algebraMap L (twT k L A l S₀) (algebraMap k L ze)) m, inc_alg, ← hfg, hst] at h1
  have hu : W₁.1.valuation (y' / inc h (ρ ^ m)) = 1 := by
    rw [map_div₀, hvw, hvy, div_self (zpow_ne_zero _ hvρ1)]
  have h2 := UniformizerRootLayer.unit hb W₁ g hg (y' / inc h (ρ ^ m)) hu
  have hgw0 : g (inc h (ρ ^ m)) ≠ 0 := by
    intro h0; exact hw0 (g.injective (h0.trans (map_zero g).symm))
  have hsplit : g y' / y' =
      (g (y' / inc h (ρ ^ m)) / (y' / inc h (ρ ^ m))) * (g (inc h (ρ ^ m)) / inc h (ρ ^ m)) := by
    rw [map_div₀]
    field_simp
  have hζ : W₁.1.valuation (algebraMap L (twT k L A l S₁) (algebraMap k L ze) ^ m) = 1 := by
    have hc1 := valuation_const_eq_one₅ ((algebraMap L (twT k L A l S₁)).comp (algebraMap k L)) W₁.1
      (fun c => W₁.2.2 c) hze0
    rw [map_zpow₀, show W₁.1.valuation (algebraMap L (twT k L A l S₁) (algebraMap k L ze)) = 1
      from hc1, one_zpow]
  rw [hsplit, ← one_mul (algebraMap L (twT k L A l S₁) (algebraMap k L ze) ^ m)]
  exact valuation_mul_sub_mul_units_lt_one W₁.1 (map_one _) hζ h2 h1

end CanonicalGeneratorLift
end G
end PadicSections
