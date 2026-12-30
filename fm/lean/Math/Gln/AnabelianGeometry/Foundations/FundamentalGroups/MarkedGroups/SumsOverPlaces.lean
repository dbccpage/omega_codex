import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedGroups.CharacterValueAtPlace

noncomputable section

namespace PadicSections
namespace G
namespace PlaceRepresentativeSums

open QuotientSectionOrbits CharacterValueAtPlace

variable {l : ℕ} (D : SdDatum l)

theorem definesSamePlace_mono {N N' : Subgroup (DatumQuotientGroup D)} (h : N' ≤ N) {x y : Option (Fin D.r) × D.E}
    (hxy : definesSamePlace (sdGen D) (N'.comap (QuotientGroup.mk' (sdJ D))) x y) :
    definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x y := by
  obtain ⟨h1, a, ha, z, hz, e⟩ := hxy
  exact ⟨h1, a, h ha, z, hz, e⟩

variable (N : Subgroup (DatumQuotientGroup D)) [N.Normal]

theorem definesSamePlace_comap_symm {x y : Option (Fin D.r) × D.E}
    (h : definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x y) :
    definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) y x := (st D N).iseqv.symm h

theorem definesSamePlace_trans {x y w : Option (Fin D.r) × D.E}
    (h : definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x y)
    (h' : definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) y w) :
    definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x w := (st D N).iseqv.trans h h'

open Classical in
theorem ind_sum (hN : IsOpen (N : Set (DatumQuotientGroup D))) {n : ℕ} (x : Option (Fin D.r) × D.E) :
    ∑ y ∈ PlaceRepresentativeSystem D N hN,
      (if definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x y then (1 : ZMod n) else 0)
      = 1 := by
  rw [Finset.sum_boole]
  obtain ⟨y0, hy0, h0⟩ := (sdReps_placeRepresentatives D N hN).1 x
  have hf : (PlaceRepresentativeSystem D N hN).filter
      (fun y => definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x y) = {y0} := by
    ext y
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, hxy⟩
      exact ((sdReps_placeRepresentatives D N hN).2 y0 hy0 y hy (definesSamePlace_trans D N h0 hxy)).symm
    · rintro rfl; exact ⟨hy0, definesSamePlace_comap_symm D N h0⟩
  rw [hf, Finset.card_singleton, Nat.cast_one]

theorem val_div {n : ℕ} (ψ₁ ψ₂ : N →* Multiplicative (ZMod n)) (x : Option (Fin D.r) × D.E) :
    val D N (ψ₁ / ψ₂) x = val D N ψ₁ x - val D N ψ₂ x := by
  unfold val sdEval
  split_ifs with h
  · rw [MonoidHom.div_apply, toAdd_div]
  · rw [sub_zero]

open Classical in
theorem sum_two (hN : IsOpen (N : Set (DatumQuotientGroup D))) {n : ℕ} (ψ : N →* Multiplicative (ZMod n))
    (x₁ x₂ : Option (Fin D.r) × D.E) (h1 : x₁.1 ≠ none) (h2 : x₂.1 ≠ none)
    (h12 : ¬ definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x₁ x₂)
    (hall : ∀ y : Option (Fin D.r) × D.E, y.1 ≠ none →
      definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x₁ y ∨
      definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x₂ y) :
    ∑ y ∈ PlaceRepresentativeSystem D N hN, val D N ψ y = val D N ψ x₁ + val D N ψ x₂ := by
  have hterm : ∀ y, val D N ψ y =
      val D N ψ x₁ * (if definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x₁ y then 1 else 0) +
      val D N ψ x₂ * (if definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x₂ y then 1 else 0) := by
    intro y
    by_cases hy : y.1 = none
    · have hn1 : ¬ definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x₁ y :=
        fun h => h1 (h.1.trans hy)
      have hn2 : ¬ definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x₂ y :=
        fun h => h2 (h.1.trans hy)
      rw [if_neg hn1, if_neg hn2, mul_zero, mul_zero, add_zero]
      have : y = (none, y.2) := Prod.ext hy rfl
      rw [this, val_none]
    · rcases hall y hy with h | h
      · have hn2 : ¬ definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x₂ y :=
          fun h' => h12 (definesSamePlace_trans D N h (definesSamePlace_comap_symm D N h'))
        rw [if_pos h, if_neg hn2, mul_one, mul_zero, add_zero, val_class D N ψ h]
      · have hn1 : ¬ definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x₁ y :=
          fun h' => h12 (definesSamePlace_trans D N h' (definesSamePlace_comap_symm D N h))
        rw [if_pos h, if_neg hn1, mul_one, mul_zero, zero_add, val_class D N ψ h]
  rw [Finset.sum_congr rfl (fun y _ => hterm y), Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ind_sum, ind_sum, mul_one, mul_one]

open Classical in
theorem sum_one (hN : IsOpen (N : Set (DatumQuotientGroup D))) {n : ℕ} (ψ : N →* Multiplicative (ZMod n))
    (x₁ : Option (Fin D.r) × D.E) (h1 : x₁.1 ≠ none)
    (hall : ∀ y : Option (Fin D.r) × D.E, y.1 ≠ none →
      definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x₁ y) :
    ∑ y ∈ PlaceRepresentativeSystem D N hN, val D N ψ y = val D N ψ x₁ := by
  have hterm : ∀ y, val D N ψ y =
      val D N ψ x₁ * (if definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x₁ y then 1 else 0) := by
    intro y
    by_cases hy : y.1 = none
    · have hn1 : ¬ definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x₁ y :=
        fun h => h1 (h.1.trans hy)
      rw [if_neg hn1, mul_zero]
      have : y = (none, y.2) := Prod.ext hy rfl
      rw [this, val_none]
    · rw [if_pos (hall y hy), mul_one, val_class D N ψ (hall y hy)]
  rw [Finset.sum_congr rfl (fun y _ => hterm y), ← Finset.mul_sum, ind_sum, mul_one]

end PlaceRepresentativeSums
end G
end PadicSections

end
