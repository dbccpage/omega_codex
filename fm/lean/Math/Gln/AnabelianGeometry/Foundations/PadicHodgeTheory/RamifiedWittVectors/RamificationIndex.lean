import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.PowerMinusOneUnit
import Gln.AnabelianGeometry.Foundations.LocalFields.UniformizerAndResidueField.TeichmullerRepresentative
noncomputable section
open Classical
namespace PadicSections.G.LocalIntegersBasic
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate PadicSections.G.LocalFieldIntegersDefinitions

variable {l : ℕ} [hl : Fact l.Prime] {k : FinitePadicSubfield l}

def mkInteger (x : ℂ_[l]) (hx : x ∈ k.1) (hn : ‖x‖ ≤ 1) : LocalFieldIntegerSubring k := ⟨⟨x, hx⟩, hn⟩

theorem integers_ext {a b : LocalFieldIntegerSubring k} (h : ((a : k.1) : ℂ_[l]) = ((b : k.1) : ℂ_[l])) : a = b :=
  Subtype.ext (Subtype.ext h)

theorem coe_coe_mul_integers (a b : LocalFieldIntegerSubring k) : (((a * b : LocalFieldIntegerSubring k) : k.1) : ℂ_[l]) = ((a : k.1) : ℂ_[l]) * ((b : k.1) : ℂ_[l]) := rfl
theorem integers_coe_add (a b : LocalFieldIntegerSubring k) : (((a + b : LocalFieldIntegerSubring k) : k.1) : ℂ_[l]) = ((a : k.1) : ℂ_[l]) + ((b : k.1) : ℂ_[l]) := rfl
theorem cpow (a : LocalFieldIntegerSubring k) (n : ℕ) : (((a ^ n : LocalFieldIntegerSubring k) : k.1) : ℂ_[l]) = ((a : k.1) : ℂ_[l]) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, coe_coe_mul_integers, ih, pow_succ]
theorem coe_natCast_integers (n : ℕ) : ((((n : LocalFieldIntegerSubring k)) : k.1) : ℂ_[l]) = (n : ℂ_[l]) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.cast_succ, integers_coe_add, ih, Nat.cast_succ]; rfl

set_option maxHeartbeats 1000000 in
theorem lunit (ϖ : k.1) (q : ℕ) (hU : IsUniformizerWithResiduePower k ϖ q) : ∃ e : ℕ, 0 < e ∧ ∃ uu vv : LocalFieldIntegerSubring k, uu * vv = 1 ∧
    (⟨ϖ, hU.2.1.le⟩ : LocalFieldIntegerSubring k) ^ e = (l : LocalFieldIntegerSubring k) * uu := by
  set y : ℂ_[l] := (ϖ : ℂ_[l])
  have hy0 : y ≠ 0 := fun h => hU.1 (Subtype.ext h)
  have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have hy1 : ‖y‖ < 1 := hU.2.1
  have hlk : (l : ℂ_[l]) ∈ k.1 := k.1.natCast_mem l
  have hl0 : (l : ℂ_[l]) ≠ 0 := by
    intro h; have := PadicSections.G.LocalFieldUniformizer.padicComplex_norm_prime₁₅ (l := l); rw [h, norm_zero] at this
    have : (0 : ℝ) < (l : ℝ)⁻¹ := by have := hl.out.pos; positivity
    linarith
  obtain ⟨i, hi⟩ := PadicSections.G.PadicUnitPowSubOne.exists_norm_eq_norm_uniformizer_zpow k ϖ q hU (l : ℂ_[l]) hlk hl0
  have hln : ‖(l : ℂ_[l])‖ < 1 := by
    rw [PadicSections.G.LocalFieldUniformizer.padicComplex_norm_prime₁₅]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hl.out.one_lt)
  have hipos : 0 < i := by
    by_contra hc; push Not at hc
    have : 1 ≤ ‖y‖ ^ i := one_le_zpow_of_nonpos₀ hyn hy1.le hc
    linarith
  obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le hipos.le
  have he : 0 < e := by exact_mod_cast hipos
  rw [zpow_natCast] at hi
  have hye : y ^ e ≠ 0 := pow_ne_zero _ hy0
  have hn1 : ‖y ^ e / l‖ = 1 := by rw [norm_div, norm_pow, hi, div_self (by positivity)]
  have hn2 : ‖(l : ℂ_[l]) / y ^ e‖ = 1 := by rw [norm_div, norm_pow, hi, div_self (by positivity)]
  refine ⟨e, he, mkInteger (y ^ e / l) (k.1.div_mem (pow_mem ϖ.2 e) hlk) hn1.le,
    mkInteger ((l : ℂ_[l]) / y ^ e) (k.1.div_mem hlk (pow_mem ϖ.2 e)) hn2.le, ?_, ?_⟩
  · apply integers_ext
    rw [coe_coe_mul_integers]
    show y ^ e / l * (l / y ^ e) = 1
    field_simp
  · apply integers_ext
    rw [cpow, coe_coe_mul_integers, coe_natCast_integers]
    show y ^ e = l * (y ^ e / l)
    field_simp
end PadicSections.G.LocalIntegersBasic
