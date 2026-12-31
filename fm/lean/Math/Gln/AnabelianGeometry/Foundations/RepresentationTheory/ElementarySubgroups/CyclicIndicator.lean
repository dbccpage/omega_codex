import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.ElementarySubgroups.RootOfUnitySums

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Subgroup

open Classical in
theorem exists_char_sum_eq_generator_indicator {G : Type} [Group G] [Finite G] (s : G) :
    ∃ (c : ℂ) (χ : zpowers s →* ℂˣ), IsIntegral ℤ c ∧ ∀ a : zpowers s,
      ∑ j : Fin (orderOf s), c ^ (j : ℕ) * (χ a : ℂ) ^ (j : ℕ) =
        if a = ⟨s, mem_zpowers s⟩ then (orderOf s : ℂ) else 0 := by
  classical
  set m := orderOf s with hmdef
  have hm : 0 < m := orderOf_pos s
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm.ne'
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm.ne'
  set ζu : ℂˣ := (hζ.isUnit hm.ne').unit
  have hζu : (ζu : ℂ) = ζ := IsUnit.unit_spec _
  set s' : zpowers s := ⟨s, mem_zpowers s⟩
  have hg : ∀ x : zpowers s, x ∈ zpowers s' := by
    intro x
    obtain ⟨i, hi⟩ := mem_zpowers_iff.1 x.2
    exact mem_zpowers_iff.2 ⟨i, Subtype.ext (by simp [s', hi])⟩
  have hos : orderOf s' = m := by
    rw [hmdef, ← Subgroup.orderOf_coe]
  have hg' : orderOf ζu ∣ orderOf s' := by
    rw [hos, ← orderOf_units, hζu, ← hζ.eq_orderOf]
  refine ⟨ζ⁻¹, monoidHomOfForallMemZpowers hg hg', (hζ.inv).isIntegral hm, fun a => ?_⟩
  obtain ⟨i, hi⟩ := mem_zpowers_iff.1 (hg a)
  have hχ : ((monoidHomOfForallMemZpowers hg hg' a : ℂˣ) : ℂ) = ζ ^ i := by
    rw [← hi, map_zpow, monoidHomOfForallMemZpowers_apply_gen, Units.val_zpow_eq_zpow_val, hζu]
  simp_rw [hχ, ← mul_pow]
  have hw : ζ⁻¹ * ζ ^ i = ζ ^ (i - 1) := by rw [zpow_sub_one₀ hζ0, mul_comm]
  rw [hw, sum_pow_fin_of_pow_eq_one _ m hm (by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
    zpow_natCast, hζ.pow_eq_one, one_zpow])]
  have hiff : ζ ^ (i - 1) = 1 ↔ a = s' := by
    rw [hζ.zpow_eq_one_iff_dvd, ← hos, orderOf_dvd_iff_zpow_eq_one, zpow_sub_one,
      mul_inv_eq_one, hi]
  by_cases h : a = s'
  · rw [if_pos (hiff.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]

end GreenBrauerCharacters
end G
end PadicSections
