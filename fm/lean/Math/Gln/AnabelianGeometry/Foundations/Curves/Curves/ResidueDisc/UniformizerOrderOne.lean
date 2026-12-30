import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ResidueDisc.ReducedDivisorValue

noncomputable section

namespace PadicSections
namespace K

open B V

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem RDiscZeroB_lt (V : HPlace K F) {τ : F} (hτ : IsUnif V τ) {m n : ℤ} :
    V.1.valuation τ ^ m < V.1.valuation τ ^ n ↔ n < m :=
  zpow_lt_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero V hτ)) hτ.1

theorem RDiscZeroB_le (V : HPlace K F) {τ : F} (hτ : IsUnif V τ) {m n : ℤ} :
    V.1.valuation τ ^ m ≤ V.1.valuation τ ^ n ↔ n ≤ m :=
  RDiscZeroA_zpow (Voc_unif_ne_zero V hτ) hτ.1

theorem RDiscZeroB_mem (V : HPlace K F) {τ f : F} (hτ : IsUnif V τ) {D : HDiv K F}
    (hD : IsDivOf K F f D) : f ∈ V.1 ↔ 0 ≤ D V := by
  rw [← V.1.valuation_le_one_iff, hD V τ hτ, ← RDiscZeroB_le V hτ (n := 0), zpow_zero]

theorem RDiscZeroB_max (V : HPlace K F) {τ f : F} (hτ : IsUnif V τ) {D : HDiv K F}
    (hD : IsDivOf K F f D) : V.1.valuation f < 1 ↔ 0 < D V := by
  rw [hD V τ hτ, ← RDiscZeroB_lt V hτ (n := 0), zpow_zero]

theorem RDiscZeroB_unif (V : HPlace K F) {τ f : F} (hτ : IsUnif V τ) {D : HDiv K F}
    (hD : IsDivOf K F f D) (h1 : D V = 1) : IsUnif V f := by
  have hv : V.1.valuation f = V.1.valuation τ := by rw [hD V τ hτ, h1, zpow_one]
  exact ⟨hv ▸ hτ.1, fun a ha => hv ▸ hτ.2 a ha⟩

theorem RDiscZeroB_one (V : HPlace K F) {τ f : F} (hτ : IsUnif V τ) {D : HDiv K F}
    (hD : IsDivOf K F f D) (hf : IsUnif V f) : D V = 1 := by
  have hv : V.1.valuation f = V.1.valuation τ :=
    le_antisymm (hτ.2 f hf.1) (hf.2 τ hτ.1)
  rw [hD V τ hτ] at hv
  have h1 := (RDiscZeroB_le V hτ (m := D V) (n := 1)).1 (by rw [hv, zpow_one])
  have h2 := (RDiscZeroB_le V hτ (m := 1) (n := D V)).1 (by rw [hv, zpow_one])
  omega

end K
end PadicSections
