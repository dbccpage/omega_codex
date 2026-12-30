import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.StabiliserMatching.ClosureIsomorphism
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.StabiliserMatching.TransportStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.RestrictionTransitivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Existence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Monotonicity
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.TowerGalois

noncomputable section

namespace PadicSections
namespace G
namespace CanonicalGeneratorTransport₂

open B FrattiniFrame TowerRestriction

theorem const_eq {k F : Type} [Field k] [Field F] (φ : k →+* F) (W : ValuationSubring F)
    (hk : ∀ c, φ c ∈ W) (c1 c2 : k) (h : W.valuation (φ c1 - φ c2) < 1) : c1 = c2 := by
  by_contra hne
  have hd : c1 - c2 ≠ 0 := sub_ne_zero.2 hne
  rw [← map_sub] at h
  have hu : IsUnit (⟨φ (c1 - c2), hk _⟩ : W) := by
    refine ⟨⟨⟨φ (c1 - c2), hk _⟩, ⟨φ (c1 - c2)⁻¹, hk _⟩, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext
      show φ (c1 - c2) * φ (c1 - c2)⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ hd, map_one]
    · apply Subtype.ext
      show φ (c1 - c2)⁻¹ * φ (c1 - c2) = 1
      rw [← map_mul, inv_mul_cancel₀ hd, map_one]
  have := (W.valuation_eq_one_iff _).1 hu
  exact absurd this (ne_of_lt h)

theorem root_const {k F : Type} [Field k] [Field F] (φ : k →+* F) {ze : k} {r : ℕ}
    (hp : IsPrimitiveRoot ze r) (hr : 0 < r) (u : F) (hu : u ^ r = 1) : ∃ c : k, u = φ c := by
  haveI : NeZero r := ⟨hr.ne'⟩
  have hp' := hp.map_of_injective φ.injective
  obtain ⟨i, -, hi⟩ := hp'.eq_pow_of_pow_eq_one hu
  exact ⟨ze ^ i, by rw [← hi, map_pow]⟩

theorem val_le_iff {F F' : Type} [Field F] [Field F'] (f : F ≃+* F') (V : ValuationSubring F)
    (V' : ValuationSubring F') (hV : ∀ x, x ∈ V ↔ f x ∈ V') (a b : F) :
    V.valuation a ≤ V.valuation b ↔ V'.valuation (f a) ≤ V'.valuation (f b) := by
  by_cases hb : b = 0
  · subst hb
    simp only [map_zero, le_zero_iff, Valuation.zero_iff]
    exact ⟨fun h => by rw [h, map_zero], fun h => f.injective (by rw [h, map_zero])⟩
  · have hb' : f b ≠ 0 := fun h => hb (f.injective (by rw [h, map_zero]))
    have key : ∀ {E : Type} [Field E] (U : ValuationSubring E) (a b : E), b ≠ 0 →
        (U.valuation a ≤ U.valuation b ↔ a / b ∈ U) := by
      intro E _ U a b hb
      rw [← U.valuation_le_one_iff, map_div₀, div_le_one₀ ((U.valuation).pos_iff.2 hb)]
    rw [key V a b hb, key V' _ _ hb', hV, map_div₀]

theorem unif_map {K F K' F' : Type} [Field K] [Field F] [Algebra K F] [Field K'] [Field F']
    [Algebra K' F'] (f : F ≃+* F') (V : HPlace K F) (V' : HPlace K' F')
    (hV : ∀ x, x ∈ V.1 ↔ f x ∈ V'.1) (t : F) (ht : IsUnif V t) : IsUnif V' (f t) := by
  have hlt : ∀ a, V.1.valuation a < 1 ↔ V'.1.valuation (f a) < 1 := by
    intro a
    have := val_le_iff f V.1 V'.1 hV 1 a
    rw [map_one, map_one, map_one] at this
    rw [← not_le, ← not_le, this]
  refine ⟨(hlt t).1 ht.1, fun a' ha' => ?_⟩
  obtain ⟨a, rfl⟩ := f.surjective a'
  exact (val_le_iff f V.1 V'.1 hV a t).1 (ht.2 a ((hlt a).2 ha'))

section tw

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

theorem const_eq_of_canonicalGeneratorAtLevel {l b : ℕ} (hl : 0 < l) {S : Set (HPlace k L)} (ze c1 : k) (W : towerPlace k L A l S)
    (si : towerGaloisGroup₂ k L A l S) (hsi : IsCanonicalGeneratorAtLevel l b ze W si) (V : HPlace k L)
    (hW : W.1.comap (algebraMap L _) = V.1) (t : L) (ht : IsUnif V t) (y : twT k L A l S)
    (hy : y ^ (l ^ b) = algebraMap L _ t)
    (hc : si y = algebraMap L _ (algebraMap k L c1) * y) : c1 = ze := by
  have ht0 : t ≠ 0 := fun h0 => Voc_unif_ne_zero V ht (by rw [h0, map_zero])
  have hat : algebraMap L (twT k L A l S) t ≠ 0 := (map_ne_zero _).2 ht0
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ hl.ne')] at hy
    exact hat hy.symm
  have hval : W.1.valuation (y ^ (l ^ b) * algebraMap L _ t ^ (-(1 : ℤ))) = 1 := by
    rw [hy, zpow_neg_one, mul_inv_cancel₀ hat, map_one]
  have h1 := hsi.2 V hW t ht 1 y hy0 hval
  rw [hc, mul_div_assoc, div_self hy0, mul_one, zpow_one] at h1
  exact const_eq ((algebraMap L _).comp (algebraMap k L)) W.1 W.2.2 c1 ze h1

theorem canonicalGenerator_apply_root_eq_mul {l b : ℕ} (hl : 0 < l) {S : Set (HPlace k L)} (ze : k) (hp : IsPrimitiveRoot ze (l ^ b))
    (W : towerPlace k L A l S) (si : towerGaloisGroup₂ k L A l S) (hsi : IsCanonicalGeneratorAtLevel l b ze W si) (V : HPlace k L)
    (hW : W.1.comap (algebraMap L _) = V.1) (t : L) (ht : IsUnif V t) (y : twT k L A l S)
    (hy : y ^ (l ^ b) = algebraMap L _ t) :
    si y = algebraMap L _ (algebraMap k L ze) * y := by
  have ht0 : t ≠ 0 := fun h0 => Voc_unif_ne_zero V ht (by rw [h0, map_zero])
  have hat : algebraMap L (twT k L A l S) t ≠ 0 := (map_ne_zero _).2 ht0
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ hl.ne')] at hy
    exact hat hy.symm
  have hu : (si y / y) ^ (l ^ b) = 1 := by
    rw [div_pow, ← map_pow, hy, AlgEquiv.commutes, div_self hat]
  obtain ⟨c0, hc0⟩ := root_const ((algebraMap L _).comp (algebraMap k L)) hp (pow_pos hl _) _ hu
  have hsy : si y = algebraMap L _ (algebraMap k L c0) * y := by
    rw [← RingHom.comp_apply, ← hc0, div_mul_cancel₀ _ hy0]
  have := const_eq_of_canonicalGeneratorAtLevel hl ze c0 W si hsi V hW t ht y hy hsy
  rwa [this] at hsy

theorem mem_tower_of_fixed_by_ker_res {l : ℕ} (hR : TowerRestrictionHypotheses k L A l) (T0 : Set (HPlace k L)) (Y : maximalProLExtension k L A l)
    (hY : ∀ g : fullTowerGaloisGroup k L A l, res l T0 Set.univ g = 1 → g Y = Y) : (Y : A) ∈ twT k L A l T0 := by
  have hmono := TowerMonotoneProof.mono_holds k L A l T0 Set.univ hR (Set.subset_univ _)
  haveI : IsGalois L (maximalProLExtension k L A l) := twT_isGalois k L A l Set.univ
  let K0 : IntermediateField L (maximalProLExtension k L A l) :=
    IntermediateField.comap (maximalProLExtension k L A l).val (twT k L A l T0)
  have hfix : Y ∈ IntermediateField.fixedField K0.fixingSubgroup := by
    rw [IntermediateField.mem_fixedField_iff]
    intro g hg
    apply hY
    refine AlgEquiv.ext fun y => Subtype.ext ?_
    have e1 := RestrictionFrattini.res_isRes RestrictionExistence₂.resEx_holds l hR (Set.subset_univ _) g y
      ⟨(y : A), hmono y.2⟩ rfl
    rw [e1]
    have : g ⟨(y : A), hmono y.2⟩ = ⟨(y : A), hmono y.2⟩ :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ y.2
    rw [this]
    rfl
  rw [InfiniteGalois.fixedField_fixingSubgroup] at hfix
  exact hfix

end tw

end CanonicalGeneratorTransport₂
end G
end PadicSections
