import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Statements

noncomputable section

namespace PadicSections
namespace G
namespace GaussRingComap

open B

theorem val_eq_one_iff {F : Type} [Field F] (V : ValuationSubring F) (x : F) :
    V.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ V ∧ x⁻¹ ∈ V := by
  constructor
  · intro h
    have hx : x ≠ 0 := by
      rintro rfl; rw [map_zero] at h; exact zero_ne_one h
    refine ⟨hx, ?_, ?_⟩
    · rw [← V.valuation_le_one_iff, h]
    · rw [← V.valuation_le_one_iff, map_inv₀, h, inv_one]
  · rintro ⟨hx, h1, h2⟩
    rw [← V.valuation_le_one_iff] at h1 h2
    rw [map_inv₀] at h2
    have h0 : 0 < V.valuation x := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).mpr hx
    exact le_antisymm h1 ((inv_le_one₀ h0).mp h2)

theorem val_comap_eq_one {F F' : Type} [Field F] [Field F'] (V : ValuationSubring F') (s : F ≃+* F')
    (x : F) : (V.comap s.toRingHom).valuation x = 1 ↔ V.valuation (s x) = 1 := by
  rw [val_eq_one_iff, val_eq_one_iff, ValuationSubring.mem_comap, ValuationSubring.mem_comap]
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_inv₀]
  rw [map_ne_zero_iff _ s.injective]

variable {K L : Type} [Field K] [Field L] [Algebra (HE.Cl K) L]

theorem val_g (u : ValuationSubring (HE.Cl K)) (g₁ : HE.GK K) (hu : ∀ a : HE.Cl K, g₁ a ∈ u ↔ a ∈ u)
    (a : HE.Cl K) : u.valuation (g₁ a) = 1 ↔ u.valuation a = 1 := by
  rw [val_eq_one_iff, val_eq_one_iff, hu, ← map_inv₀, hu, map_ne_zero_iff _ g₁.injective]

theorem gaussL_comap (u : ValuationSubring (HE.Cl K)) (t : L) (V : ValuationSubring L)
    (hV : TowerReductionStatements.GaussL (K := K) u t V) (g₁ : HE.GK K) (σL : L ≃+* L)
    (hσ : ∀ c : HE.Cl K, σL (algebraMap _ L c) = algebraMap _ L (g₁ c)) (ht : σL t = t)
    (hu : ∀ a : HE.Cl K, g₁ a ∈ u ↔ a ∈ u) :
    TowerReductionStatements.GaussL (K := K) u t (V.comap σL.toRingHom) := by
  refine ⟨fun c => ?_, fun f hf hf1 => ?_⟩
  · rw [ValuationSubring.mem_comap]
    show σL (algebraMap _ L c) ∈ V ↔ _
    rw [hσ, hV.1, hu]
  · rw [val_comap_eq_one]
    have hc : (σL : L →+* L).comp (algebraMap (HE.Cl K) L) =
        (algebraMap (HE.Cl K) L).comp (g₁ : HE.Cl K →+* HE.Cl K) := by
      ext c; exact hσ c
    have he : σL (f.eval₂ (algebraMap (HE.Cl K) L) t) =
        (f.map (g₁ : HE.Cl K →+* HE.Cl K)).eval₂ (algebraMap (HE.Cl K) L) t := by
      rw [Polynomial.eval₂_map, ← hc]
      have := Polynomial.hom_eval₂ f (algebraMap (HE.Cl K) L) (σL : L →+* L) t
      rw [RingHom.coe_coe] at this
      rw [this, ht]
    rw [he]
    apply hV.2
    · intro i
      rw [Polynomial.coeff_map]
      exact (hu _).mpr (hf i)
    · obtain ⟨i, hi⟩ := hf1
      refine ⟨i, ?_⟩
      rw [Polynomial.coeff_map]
      exact (val_g u g₁ hu _).mpr hi

theorem gaussValuation_stable_under_action {T : Type} [Field T] [Algebra L T] (u : ValuationSubring (HE.Cl K)) (t : L)
    (W : ValuationSubring T) (hW : TowerReductionStatements.GaussL (K := K) u t (W.comap (algebraMap L T)))
    (huniq : ∀ W' : ValuationSubring T, TowerReductionStatements.GaussL (K := K) u t (W'.comap (algebraMap L T)) → W' = W)
    (g₁ : HE.GK K) (σL : L ≃+* L)
    (hσ : ∀ c : HE.Cl K, σL (algebraMap _ L c) = algebraMap _ L (g₁ c)) (ht : σL t = t)
    (hu : ∀ a : HE.Cl K, g₁ a ∈ u ↔ a ∈ u) (gh : T ≃+* T)
    (hgh : ∀ y : L, gh (algebraMap L T y) = algebraMap L T (σL y)) :
    W.comap gh.toRingHom = W := by
  apply huniq
  have he : (W.comap gh.toRingHom).comap (algebraMap L T) =
      (W.comap (algebraMap L T)).comap σL.toRingHom := by
    ext y
    simp only [ValuationSubring.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hgh]
  rw [he]
  exact gaussL_comap u t _ hW g₁ σL hσ ht hu

end GaussRingComap
end G
end PadicSections
