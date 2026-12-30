import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.Defs
import Gln.AnabelianGeometry.Foundations.LocalFields.NormOneUnits.PrincipalUnits
namespace PadicSections.G.PadicUnitGroups
open PadicSections.G.SectionDatumSenTheory
theorem norm_eq_one_of_norm_sub_one_lt₅ {l : ℕ} [Fact l.Prime] (a : ℂ_[l]) (ha : ‖a - 1‖ < 1) : ‖a‖ = 1 := by
  have h : ‖a - 1‖ ≠ ‖(1 : ℂ_[l])‖ := by rw [norm_one]; exact ha.ne
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h
  rw [sub_add_cancel, norm_one] at this
  rw [this]; exact max_eq_right ha.le
def NormOneUnits {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) : Subgroup ℂ_[l]ˣ where
  carrier := {u | (u : ℂ_[l]) ∈ k.1 ∧ ‖(u : ℂ_[l])‖ = 1}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul]; exact mul_mem ha hb
    · rw [Units.val_mul, norm_mul, ha', hb', one_mul]
  one_mem' := ⟨by rw [Units.val_one]; exact one_mem _, by rw [Units.val_one, norm_one]⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨?_, ?_⟩
    · rw [Units.val_inv_eq_inv_val]; exact inv_mem ha
    · rw [Units.val_inv_eq_inv_val, norm_inv, ha', inv_one]
def PadicComplexPrincipalUnits (l : ℕ) [Fact l.Prime] : Subgroup ℂ_[l]ˣ where
  carrier := {u | ‖(u : ℂ_[l]) - 1‖ < 1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Units.val_mul] at *
    have hna : ‖(a : ℂ_[l])‖ = 1 := norm_eq_one_of_norm_sub_one_lt₅ _ ha
    have e : (a : ℂ_[l]) * b - 1 = a * (b - 1) + (a - 1) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ha)
    rw [norm_mul, hna, one_mul]; exact hb
  one_mem' := by simp
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    have hna : ‖(a : ℂ_[l])‖ = 1 := norm_eq_one_of_norm_sub_one_lt₅ _ ha
    have ha0 : (a : ℂ_[l]) ≠ 0 := a.ne_zero
    rw [Units.val_inv_eq_inv_val]
    have e : (a : ℂ_[l])⁻¹ - 1 = (1 - a) * (a : ℂ_[l])⁻¹ := by field_simp
    rw [e, norm_mul, norm_inv, hna, inv_one, mul_one, norm_sub_rev]; exact ha
theorem isCompact_normOne₂ {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) :
    IsCompact {y : ℂ_[l] | y ∈ k.1 ∧ ‖y‖ = 1} := by
  let V : Submodule ℚ_[l] ℂ_[l] := k.1.toSubalgebra.toSubmodule
  haveI : FiniteDimensional ℚ_[l] V := k.2
  haveI : ProperSpace V := FiniteDimensional.proper ℚ_[l] V
  have hc : IsCompact (Metric.sphere (0 : V) 1) := isCompact_sphere 0 1
  have hi := hc.image continuous_subtype_val
  convert hi using 1
  ext y
  constructor
  · rintro ⟨hy, hn⟩
    exact ⟨⟨y, hy⟩, by rw [mem_sphere_zero_iff_norm]; exact hn, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hv
    exact ⟨v.2, hv⟩
end PadicSections.G.PadicUnitGroups
