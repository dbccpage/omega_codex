import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ResidueData

namespace PadicSections.G.HR

variable {R K L : Type} [CommRing R] [Field K] [Field L] (ι : R →+* K) (χ : R →+* L)

def fractionSetNonvanishingDenom : Set K := {h | ∃ f g : R, χ g ≠ 0 ∧ h = ι f / ι g}

theorem gaussSetIsValuationRingAll_frac_ne (hι : Function.Injective ι) {g : R} (hg : χ g ≠ 0) : ι g ≠ 0 := by
  intro h; apply hg; rw [(map_eq_zero_iff ι hι).1 h, map_zero]

theorem gaussSetIsValuationRingAll_frac_wd (hι : Function.Injective ι) (f g f' g' : R) (hg : χ g ≠ 0)
    (hg' : χ g' ≠ 0) (h : ι f / ι g = ι f' / ι g') : χ f / χ g = χ f' / χ g' := by
  rw [div_eq_div_iff (gaussSetIsValuationRingAll_frac_ne ι χ hι hg) (gaussSetIsValuationRingAll_frac_ne ι χ hι hg')] at h
  have h2 : ι (f * g') = ι (f' * g) := by rw [map_mul, map_mul]; exact h
  have h3 := congrArg χ (hι h2)
  rw [map_mul, map_mul] at h3
  rw [div_eq_div_iff hg hg']
  exact h3

theorem gaussSetIsValuationRingAll_frac_one : χ (1 : R) ≠ 0 := by rw [map_one]; exact one_ne_zero

def fractionSubringNonvanishingDenom (hι : Function.Injective ι) : Subring K where
  carrier := fractionSetNonvanishingDenom ι χ
  mul_mem' := by
    rintro _ _ ⟨f, g, hg, rfl⟩ ⟨f', g', hg', rfl⟩
    exact ⟨f * f', g * g', by rw [map_mul]; exact mul_ne_zero hg hg', by
      rw [map_mul, map_mul, div_mul_div_comm]⟩
  one_mem' := ⟨1, 1, gaussSetIsValuationRingAll_frac_one χ, by simp⟩
  add_mem' := by
    rintro _ _ ⟨f, g, hg, rfl⟩ ⟨f', g', hg', rfl⟩
    exact ⟨f * g' + g * f', g * g', by rw [map_mul]; exact mul_ne_zero hg hg', by
      rw [map_add, map_mul, map_mul, map_mul,
        div_add_div _ _ (gaussSetIsValuationRingAll_frac_ne ι χ hι hg) (gaussSetIsValuationRingAll_frac_ne ι χ hι hg')]⟩
  zero_mem' := ⟨0, 1, gaussSetIsValuationRingAll_frac_one χ, by simp⟩
  neg_mem' := by
    rintro _ ⟨f, g, hg, rfl⟩
    exact ⟨-f, g, hg, by rw [map_neg, neg_div]⟩

open Classical in
noncomputable def fractionResidueMap (h : K) : L :=
  if hh : h ∈ fractionSetNonvanishingDenom ι χ then χ hh.choose / χ hh.choose_spec.choose else 0

theorem fractionResidueMap_eq (hι : Function.Injective ι) (f g : R) (hg : χ g ≠ 0) :
    fractionResidueMap ι χ (ι f / ι g) = χ f / χ g := by
  have hm : ι f / ι g ∈ fractionSetNonvanishingDenom ι χ := ⟨f, g, hg, rfl⟩
  unfold fractionResidueMap
  rw [dif_pos hm]
  obtain ⟨hg0, h0⟩ := hm.choose_spec.choose_spec
  exact gaussSetIsValuationRingAll_frac_wd ι χ hι _ _ _ _ hg0 hg h0.symm

noncomputable def fractionResidueData (hι : Function.Injective ι)
    (val : ∀ x : K, x ∈ fractionSetNonvanishingDenom ι χ ∨ x⁻¹ ∈ fractionSetNonvanishingDenom ι χ)
    (surj : ∀ y : L, ∃ f g : R, χ g ≠ 0 ∧ χ f / χ g = y) : residueMapData K L where
  S := fractionSubringNonvanishingDenom ι χ hι
  Φ := fractionResidueMap ι χ
  map_one := by
    have := fractionResidueMap_eq ι χ hι 1 1 (gaussSetIsValuationRingAll_frac_one χ)
    simpa using this
  map_add := by
    rintro _ ⟨f, g, hg, rfl⟩ _ ⟨f', g', hg', rfl⟩
    have hgg : χ (g * g') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hg hg'
    have key : ι f / ι g + ι f' / ι g' = ι (f * g' + g * f') / ι (g * g') := by
      rw [map_add, map_mul, map_mul, map_mul,
        div_add_div _ _ (gaussSetIsValuationRingAll_frac_ne ι χ hι hg) (gaussSetIsValuationRingAll_frac_ne ι χ hι hg')]
    rw [key, fractionResidueMap_eq ι χ hι _ _ hgg, fractionResidueMap_eq ι χ hι _ _ hg,
      fractionResidueMap_eq ι χ hι _ _ hg', map_add, map_mul, map_mul, map_mul,
      div_add_div _ _ hg hg']
  map_mul := by
    rintro _ ⟨f, g, hg, rfl⟩ _ ⟨f', g', hg', rfl⟩
    have hgg : χ (g * g') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hg hg'
    have key : ι f / ι g * (ι f' / ι g') = ι (f * f') / ι (g * g') := by
      rw [map_mul, map_mul, div_mul_div_comm]
    rw [key, fractionResidueMap_eq ι χ hι _ _ hgg, fractionResidueMap_eq ι χ hι _ _ hg,
      fractionResidueMap_eq ι χ hι _ _ hg', map_mul, map_mul, div_mul_div_comm]
  inv_mem := by
    rintro _ ⟨f, g, hg, rfl⟩ h
    rw [fractionResidueMap_eq ι χ hι _ _ hg] at h
    have hf : χ f ≠ 0 := by intro h0; apply h; rw [h0, zero_div]
    exact ⟨g, f, hf, by rw [inv_div]⟩
  val := val
  surj y := by
    obtain ⟨f, g, hg, rfl⟩ := surj y
    exact ⟨_, ⟨f, g, hg, rfl⟩, fractionResidueMap_eq ι χ hι _ _ hg⟩

theorem fractionResidueData_S (hι : Function.Injective ι) val surj (x : K) :
    x ∈ (fractionResidueData ι χ hι val surj).S ↔ x ∈ fractionSetNonvanishingDenom ι χ := Iff.rfl

theorem fractionResidueData_Φ (hι : Function.Injective ι) val surj (x : K) :
    (fractionResidueData ι χ hι val surj).Φ x = fractionResidueMap ι χ x := rfl

end PadicSections.G.HR
