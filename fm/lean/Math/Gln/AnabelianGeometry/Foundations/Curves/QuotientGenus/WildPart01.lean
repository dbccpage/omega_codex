import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.Lemmas
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem valuation_le_poleDivisor_iff {x : F} {D : HDiv k F} (hD : IsDivOf k F x D) (m : ℕ)
    (f : F) (V : HPlace k F) (t : F) (ht : IsUnif V t) :
    V.1.valuation f ≤ V.1.valuation t ^ (-((m • PadicSections.O.DivisorPolePart₂ D) V)) ↔
      ((x ∈ V.1 → f ∈ V.1) ∧ (x ∉ V.1 → f / x ^ m ∈ V.1)) := by
  have hq0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have hq1 : V.1.valuation t < 1 := ht.1
  have hvx : V.1.valuation x = V.1.valuation t ^ (D V) := hD V t ht
  have hxV : x ∈ V.1 ↔ 0 ≤ D V := by
    rw [← V.1.valuation_le_one_iff, hvx]
    constructor
    · intro h
      by_contra hn
      push Not at hn
      have : 1 < V.1.valuation t ^ (D V) :=
        one_lt_zpow_of_neg₀ (zero_lt_iff.2 hq0) hq1 hn
      exact absurd h (not_le.2 this)
    · intro h
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h
      rw [hn, zpow_natCast]
      exact pow_le_one' hq1.le n
  rw [Finsupp.smul_apply, PadicSections.O.poleDivisor_apply₃, nsmul_eq_mul]
  by_cases ha : 0 ≤ D V
  · have hm : max (-(D V)) 0 = 0 := max_eq_right (by linarith)
    rw [hm, mul_zero, neg_zero, zpow_zero, V.1.valuation_le_one_iff]
    constructor
    · intro h; exact ⟨fun _ => h, fun h' => absurd (hxV.2 ha) h'⟩
    · intro h; exact h.1 (hxV.2 ha)
  · push Not at ha
    have hm : max (-(D V)) 0 = -(D V) := max_eq_left (by linarith)
    have hxn : x ∉ V.1 := fun h => absurd (hxV.1 h) (not_le.2 ha)
    rw [hm]
    have hpos : (0 : _) < V.1.valuation t ^ (D V) := zero_lt_iff.2 (zpow_ne_zero _ hq0)
    have e : V.1.valuation t ^ (-((m : ℤ) * -(D V))) = (V.1.valuation t ^ (D V)) ^ m := by
      rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
    have key : f / x ^ m ∈ V.1 ↔ V.1.valuation f ≤ (V.1.valuation t ^ (D V)) ^ m := by
      rw [← V.1.valuation_le_one_iff, map_div₀, map_pow, hvx, div_le_one₀ (pow_pos hpos m)]
    rw [e]
    constructor
    · intro h; exact ⟨fun h' => absurd h' hxn, fun _ => key.2 h⟩
    · intro h; exact key.1 (h.2 hxn)

theorem mem_riemannRoch_poleDivisor_iff [IsAlgClosed k] (hF : IsFunField k F) {x : F} {D : HDiv k F}
    (hD : IsDivOf k F x D) (m : ℕ) (f : F) :
    InL (m • PadicSections.O.DivisorPolePart₂ D) f ↔
      ∀ V : HPlace k F, (x ∈ V.1 → f ∈ V.1) ∧ (x ∉ V.1 → f / x ^ m ∈ V.1) := by
  constructor
  · intro h V
    obtain ⟨t, ht⟩ := PadicSections.K.exists_isUnif_of_isFunField₄ hF V
    exact (valuation_le_poleDivisor_iff hD m f V t ht).1 (h V t ht)
  · intro h V t ht
    exact (valuation_le_poleDivisor_iff hD m f V t ht).2 (h V)

end G
end PadicSections
