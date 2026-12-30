import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Reduction

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

theorem valuation_eq_one_iff_mem_inv_mem₂ {K : Type} [Field K] (v : ValuationSubring K) (x : K) :
    v.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ v ∧ x⁻¹ ∈ v := by
  constructor
  · intro h
    have hx : x ≠ 0 := by rintro rfl; simp at h
    refine ⟨hx, (v.valuation_le_one_iff x).1 h.le, (v.valuation_le_one_iff _).1 ?_⟩
    rw [map_inv₀, h, inv_one]
  · rintro ⟨hx, h1, h2⟩
    have a := (v.valuation_le_one_iff x).2 h1
    have b := (v.valuation_le_one_iff _).2 h2
    rw [map_inv₀] at b
    have hz : v.valuation x ≠ 0 := (map_ne_zero _).2 hx
    exact le_antisymm a ((inv_le_one₀ (zero_lt_iff.2 hz)).1 b)

theorem valuation_comap_ringEquiv_eq_one_iff {K L : Type} [Field K] [Field L] (σ : K ≃+* L)
    (v : ValuationSubring L) (x : K) :
    (v.comap (σ : K →+* L)).valuation x = 1 ↔ v.valuation (σ x) = 1 := by
  rw [valuation_eq_one_iff_mem_inv_mem₂, valuation_eq_one_iff_mem_inv_mem₂, ValuationSubring.mem_comap, ValuationSubring.mem_comap]
  simp [map_inv₀]

def comapValuationRingEquiv₂ {K L : Type} [Field K] [Field L] (σ : K ≃+* L) (v : ValuationSubring L) :
    v.comap (σ : K →+* L) ≃+* v where
  toFun x := ⟨σ x, ValuationSubring.mem_comap.1 x.2⟩
  invFun x := ⟨σ.symm x, ValuationSubring.mem_comap.2 (by simpa using x.2)⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_mul' x y := by ext; simp
  map_add' x y := by ext; simp

theorem card_residueField_eq_of_mem_SS_map {k3 L L' : Type} [Field k3] [Field L] [Field L'] [Algebra k3 L]
    [Algebra k3 L'] (σ : L ≃ₐ[k3] L') (y : L) (Fs : Finset k3) (c : ℕ)
    (h : ∀ v ∈ NonUnitPlacesOfTranslates k3 y Fs, Nat.card (IsLocalRing.ResidueField v) = c) :
    ∀ v ∈ NonUnitPlacesOfTranslates k3 (σ y) Fs, Nat.card (IsLocalRing.ResidueField v) = c := by
  intro v hv
  obtain ⟨⟨hne, hk⟩, hval⟩ := hv
  set w := v.comap (σ.toRingEquiv : L →+* L')
  have hw : w ∈ NonUnitPlacesOfTranslates k3 y Fs := by
    refine ⟨⟨?_, fun x => ?_⟩, ?_⟩
    · intro htop
      apply hne
      ext z
      simp only [ValuationSubring.mem_top, iff_true]
      have : σ.symm z ∈ w := by rw [htop]; trivial
      simpa [w, ValuationSubring.mem_comap] using this
    · show σ (algebraMap k3 L x) ∈ v
      rw [AlgEquiv.commutes]; exact hk x
    · rcases hval with h1 | ⟨a, ha, h2⟩
      · left; rw [Ne, valuation_comap_ringEquiv_eq_one_iff]; exact h1
      · right; refine ⟨a, ha, ?_⟩
        rw [Ne, valuation_comap_ringEquiv_eq_one_iff]
        simpa [AlgEquiv.commutes] using h2
  rw [← h w hw]
  exact Nat.card_congr (IsLocalRing.ResidueField.mapEquiv (comapValuationRingEquiv₂ σ.toRingEquiv v)).toEquiv.symm

end KummerReductionSourceData
end G
end PadicSections
