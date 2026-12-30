import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.RayClassCount

noncomputable section

namespace PadicSections
namespace G
namespace PrincipalDivisorValuation

open PadicSections.B

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem unif_pos {V : HPlace ka K} {t : K} (ht : IsUnif V t) : 0 < V.1.valuation t :=
  zero_lt_iff.2 (Voc_unif_ne_zero V ht)

theorem div_unique (hu : ∀ V : HPlace ka K, ∃ t : K, IsUnif V t) {a : K} {P Q : HDiv ka K}
    (hP : IsDivOf ka K a P) (hQ : IsDivOf ka K a Q) : P = Q := by
  ext V
  obtain ⟨t, ht⟩ := hu V
  have h := (hP V t ht).symm.trans (hQ V t ht)
  exact zpow_right_injective₀ (unif_pos ht) (ne_of_lt ht.1) h

theorem div_mul {a b : K} {P Q : HDiv ka K} (hP : IsDivOf ka K a P) (hQ : IsDivOf ka K b Q) :
    IsDivOf ka K (a * b) (P + Q) := by
  intro V t ht
  rw [map_mul, hP V t ht, hQ V t ht, Finsupp.add_apply, zpow_add₀ (unif_pos ht).ne']

theorem div_inv {a : K} {P : HDiv ka K} (hP : IsDivOf ka K a P) : IsDivOf ka K a⁻¹ (-P) := by
  intro V t ht
  rw [map_inv₀, hP V t ht, Finsupp.neg_apply, zpow_neg]

theorem mem_riemannRoch_iff_of_isDivOf (hu : ∀ V : HPlace ka K, ∃ t : K, IsUnif V t) {a : K} {P : HDiv ka K}
    (hP : IsDivOf ka K a P) (D : HDiv ka K) : InL D a ↔ ∀ V, 0 ≤ D V + P V := by
  constructor
  · intro h V
    obtain ⟨t, ht⟩ := hu V
    have h1 := h V t ht
    rw [hP V t ht, zpow_le_zpow_iff_right_of_lt_one₀ (unif_pos ht) ht.1] at h1
    omega
  · intro h V t ht
    rw [hP V t ht, zpow_le_zpow_iff_right_of_lt_one₀ (unif_pos ht) ht.1]
    have := h V
    omega

theorem val_one_iff {a : K} {P : HDiv ka K} (hP : IsDivOf ka K a P) {V : HPlace ka K} {t : K}
    (ht : IsUnif V t) : V.1.valuation a = 1 ↔ P V = 0 := by
  rw [hP V t ht]
  constructor
  · intro h
    exact zpow_right_injective₀ (unif_pos ht) (ne_of_lt ht.1) (h.trans (zpow_zero _).symm)
  · intro h; rw [h, zpow_zero]

theorem const_val {c : ka} (hc : c ≠ 0) (V : HPlace ka K) : V.1.valuation (algebraMap ka K c) = 1 := by
  have h1 : V.1.valuation (algebraMap ka K c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 : V.1.valuation (algebraMap ka K c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  rw [map_inv₀, map_inv₀] at h2
  have h0 : V.1.valuation (algebraMap ka K c) ≠ 0 := by
    simpa using hc
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h2)

theorem val_one_of_near {V : HPlace ka K} {a : K} (h : V.1.valuation (a - 1) < 1) :
    V.1.valuation a = 1 := by
  have e : a = (a - 1) + 1 := by ring
  have h' : V.1.valuation (a - 1) < V.1.valuation (1 : K) := by rw [map_one]; exact h
  calc V.1.valuation a = V.1.valuation ((a - 1) + 1) := by rw [← e]
    _ = V.1.valuation (1 : K) := Valuation.map_add_eq_of_lt_right _ h'
    _ = 1 := map_one _

end PrincipalDivisorValuation
end G
end PadicSections
