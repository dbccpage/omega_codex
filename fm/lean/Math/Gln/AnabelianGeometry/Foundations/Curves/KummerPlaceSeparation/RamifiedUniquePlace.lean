import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaceSeparation.RamifiedDivision

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {F F' : Type} [Field F] [Field F'] [Algebra F F']

theorem valuationSubring_le_of_kummer_ramified (P : ValuationSubring F) {t : F} (ht0 : t ≠ 0)
    (htu : P.valuation t < 1) (htmax : ∀ a : F, P.valuation a < 1 → P.valuation a ≤ P.valuation t)
    (hdisc : ∀ a : F, a ≠ 0 → ∃ n : ℤ, P.valuation a = P.valuation t ^ n)
    {l : ℕ} (hl : l.Prime) {f : F} {m : ℤ} (hfm : P.valuation f = P.valuation t ^ m)
    (hlm : ¬ (l : ℤ) ∣ m) {y : F'} (hy : y ^ l = algebraMap F F' f)
    (hgen : IntermediateField.adjoin F ({y} : Set F') = ⊤) (Q₁ Q₂ : ValuationSubring F')
    (h₁ : Q₁.comap (algebraMap F F') = P) (h₂ : Q₂.comap (algebraMap F F') = P) : Q₁ ≤ Q₂ := by
  obtain ⟨a, b, hab⟩ := exists_mul_add_mul_eq_one_of_prime_not_dvd hl hlm
  have hl0 : 0 < l := hl.pos
  have hvt : P.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht0
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [map_zero] at hfm
    exact zpow_ne_zero m hvt hfm.symm
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hl0.ne', eq_comm, map_eq_zero_iff _ (algebraMap F F').injective] at hy
    exact hf0 hy
  set t' := algebraMap F F' t with ht'
  have ht'0 : t' ≠ 0 := (map_ne_zero_iff _ (algebraMap F F').injective).2 ht0
  set π : F' := y ^ a * t' ^ b with hπ
  set τ : F := f ^ a * t ^ (b * l) with hτ
  have hπτ : algebraMap F F' τ = π ^ l := by
    rw [hτ, hπ, map_mul, map_zpow₀, map_zpow₀, ← hy, mul_pow, ← zpow_natCast, ← zpow_natCast,
      ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_comm (l : ℤ) a]
  have hτt : P.valuation τ = P.valuation t := by
    rw [hτ, map_mul, map_zpow₀, map_zpow₀, hfm, ← zpow_mul, ← zpow_add₀ hvt, mul_comm m a, hab,
      zpow_one]
  have hτ0 : τ ≠ 0 := by
    intro h; rw [h, map_zero] at hτt; exact hvt hτt.symm
  have hπ0 : π ≠ 0 := mul_ne_zero (zpow_ne_zero _ hy0) (zpow_ne_zero _ ht'0)
  have hlt : ∀ Q : ValuationSubring F', Q.comap (algebraMap F F') = P → Q.valuation π < 1 := by
    intro Q hQ
    have h1 : Q.valuation (π ^ l) < 1 := by
      rw [← hπτ, valuation_algebraMap_lt_one_iff₂ hQ, hτt]; exact htu
    by_contra h
    push Not at h
    rw [map_pow] at h1
    exact absurd (one_le_pow₀ h) (not_le.2 h1)
  have hπint : IsIntegral F π := ⟨X ^ l - C τ, monic_X_pow_sub_C τ hl0.ne', by simp [hπτ]⟩
  have hyπ : y = π ^ m * algebraMap F F' (f ^ b * t ^ (-(b * m))) := by
    have e1 : π ^ m = y ^ (a * m) * t' ^ (b * m) := by rw [hπ, mul_zpow, ← zpow_mul, ← zpow_mul]
    have e2 : algebraMap F F' (f ^ b * t ^ (-(b * m))) = y ^ ((l : ℤ) * b) * t' ^ (-(b * m)) := by
      rw [map_mul, map_zpow₀, map_zpow₀, ← hy, ← zpow_natCast, ← zpow_mul]
    rw [e1, e2]
    have e3 : y ^ (a * m) * t' ^ (b * m) * (y ^ ((l : ℤ) * b) * t' ^ (-(b * m))) =
        y ^ (a * m + (l : ℤ) * b) * t' ^ (b * m + -(b * m)) := by
      rw [zpow_add₀ hy0, zpow_add₀ ht'0]; ring
    rw [e3, show a * m + (l : ℤ) * b = 1 by linarith, add_neg_cancel, zpow_one, zpow_zero, mul_one]
  have htop : IntermediateField.adjoin F ({π} : Set F') = ⊤ := by
    refine adjoin_eq_top_of_generator_mem hgen ?_
    rw [hyπ]
    exact mul_mem (zpow_mem (IntermediateField.mem_adjoin_simple_self F π) _)
      (IntermediateField.algebraMap_mem _ _)
  have hg := exists_eq_aeval_of_adjoin_eq_top hπint htop
  have hτP : τ ∈ P := (P.valuation_le_one_iff _).1 (hτt ▸ htu.le)
  have hN := exists_mul_pow_mem_of_uniformizer htu ht0 hdisc hτt
  have hrep := exists_eq_valuationCoeffPoly_div_pow P π π τ l hτP hπτ hπ0 hg hN
  have hπ2 : π ∈ Q₂ := (Q₂.valuation_le_one_iff _).1 (hlt Q₂ h₂).le
  have hπ1 : π ∈ Q₁ := (Q₁.valuation_le_one_iff _).1 (hlt Q₁ h₁).le
  have hdesc := div_pow_mem_of_div_pow_mem Q₁ Q₂ (ValuationCoeffPolySubring P π) π hπ0 (hlt Q₁ h₁)
    (valuationCoeffPolySubring_sub P Q₁ h₁ hπ1) (valuationCoeffPolySubring_sub P Q₂ h₂ hπ2)
    (ramified_kummer_division_step h₁ h₂ htmax hτt hτ0 hl0 (hlt Q₁ h₁) hπ2 hπτ)
  intro x hx
  obtain ⟨n, r, hr, rfl⟩ := hrep x
  exact hdesc n r hr hx

theorem valuationSubring_eq_of_kummer_ramified (P : ValuationSubring F) {t : F} (ht0 : t ≠ 0)
    (htu : P.valuation t < 1) (htmax : ∀ a : F, P.valuation a < 1 → P.valuation a ≤ P.valuation t)
    (hdisc : ∀ a : F, a ≠ 0 → ∃ n : ℤ, P.valuation a = P.valuation t ^ n)
    {l : ℕ} (hl : l.Prime) {f : F} {m : ℤ} (hfm : P.valuation f = P.valuation t ^ m)
    (hlm : ¬ (l : ℤ) ∣ m) {y : F'} (hy : y ^ l = algebraMap F F' f)
    (hgen : IntermediateField.adjoin F ({y} : Set F') = ⊤) (Q₁ Q₂ : ValuationSubring F')
    (h₁ : Q₁.comap (algebraMap F F') = P) (h₂ : Q₂.comap (algebraMap F F') = P) : Q₁ = Q₂ :=
  le_antisymm (valuationSubring_le_of_kummer_ramified P ht0 htu htmax hdisc hl hfm hlm hy hgen Q₁ Q₂ h₁ h₂)
    (valuationSubring_le_of_kummer_ramified P ht0 htu htmax hdisc hl hfm hlm hy hgen Q₂ Q₁ h₂ h₁)

end G
end PadicSections
