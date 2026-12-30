import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

def PoleDivisorPart {K F : Type} [Field K] [Field F] [Algebra K F] (D : HDiv K F) :
    HDiv K F :=
  Finsupp.mapRange (fun n : ℤ => max (-n) 0) (by simp) D

theorem poleDivisor_bound_at_place_iff {K F : Type} [Field K] [Field F] [Algebra K F] {x : F}
    {D : HDiv K F} (hD : IsDivOf K F x D) (m : ℕ) (z : F) (V : HPlace K F) (t : F)
    (ht : IsUnif V t) :
    V.1.valuation z ≤ V.1.valuation t ^ (-(((m : ℤ) • PoleDivisorPart D) V)) ↔
      ((V.1.valuation x ≤ 1 → V.1.valuation z ≤ 1) ∧
        (1 ≤ V.1.valuation x → V.1.valuation z ≤ V.1.valuation x ^ m)) := by
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero V ht)
  have h1 : V.1.valuation t < 1 := ht.1
  have hx := hD V t ht
  have happ : ((m : ℤ) • PoleDivisorPart D) V = (m : ℤ) * max (-(D V)) 0 := by
    simp [PoleDivisorPart]
  rw [happ, hx]
  rcases le_or_gt 0 (D V) with hDV | hDV
  · have hmax : max (-(D V)) 0 = 0 := max_eq_right (by omega)
    rw [hmax, mul_zero, neg_zero, zpow_zero]
    have hle : V.1.valuation t ^ D V ≤ 1 := (zpow_le_one_iff_right_of_lt_one₀ h0 h1).2 hDV
    constructor
    · intro hz
      refine ⟨fun _ => hz, fun hge => ?_⟩
      have : D V ≤ 0 := (one_le_zpow_iff_right_of_lt_one₀ h0 h1).1 hge
      have hD0 : D V = 0 := le_antisymm this hDV
      rw [hD0, zpow_zero, one_pow]; exact hz
    · intro H; exact H.1 hle
  · have hmax : max (-(D V)) 0 = -(D V) := max_eq_left (by omega)
    rw [hmax]
    have hgt : 1 < V.1.valuation t ^ D V := (one_lt_zpow_iff_right_of_lt_one₀ h0 h1).2 hDV
    have he : V.1.valuation t ^ (-((m : ℤ) * -(D V))) = (V.1.valuation t ^ D V) ^ m := by
      rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
    rw [he]
    constructor
    · intro hz
      exact ⟨fun hle => absurd hle (not_le.2 hgt), fun _ => hz⟩
    · intro H; exact H.2 hgt.le

theorem inL_poleDivisor_iff_valuation_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (hunif : ∀ V : HPlace K F, ∃ t : F, IsUnif V t) {x : F} {D : HDiv K F}
    (hD : IsDivOf K F x D) (m : ℕ) (z : F) :
    InL ((m : ℤ) • PoleDivisorPart D) z ↔ ∀ V : HPlace K F,
      (V.1.valuation x ≤ 1 → V.1.valuation z ≤ 1) ∧
        (1 ≤ V.1.valuation x → V.1.valuation z ≤ V.1.valuation x ^ m) := by
  constructor
  · intro H V
    obtain ⟨t, ht⟩ := hunif V
    exact (poleDivisor_bound_at_place_iff hD m z V t ht).1 (H V t ht)
  · intro H V t ht
    exact (poleDivisor_bound_at_place_iff hD m z V t ht).2 (H V)

end G
end PadicSections
