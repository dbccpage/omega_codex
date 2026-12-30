import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.Statements
import Gln.AnabelianGeometry.Foundations.LocalFields.UniformizerAndResidueField.Uniformizer
noncomputable section
open Classical
namespace PadicSections.G.PadicUnitPowSubOne
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate PadicSections.G.LocalFieldIntegersDefinitions

variable {l : ℕ} [hl : Fact l.Prime]

theorem exists_norm_eq_norm_uniformizer_zpow (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) (hU : IsUniformizerWithResiduePower k ϖ q) (a : ℂ_[l]) (ha : a ∈ k.1) (ha0 : a ≠ 0) :
    ∃ i : ℤ, ‖a‖ = ‖(ϖ : ℂ_[l])‖ ^ i := by
  set y : ℂ_[l] := (ϖ : ℂ_[l])
  have hyk : y ∈ k.1 := ϖ.2
  have hle : ∀ a ∈ k.1, ‖a‖ < 1 → ‖a‖ ≤ ‖y‖ := fun a ha h => (hU.2.2.2 a ha).1 h
  have hy0' : y ≠ 0 := fun h => hU.1 (Subtype.ext h)
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy0'
  have hm1' : ‖y‖ < 1 := hU.2.1
  have hyi : 1 < ‖y‖⁻¹ := one_lt_inv₀ hy0 |>.2 hm1'
  obtain ⟨j, hj1, hj2⟩ := exists_mem_Ico_zpow (norm_pos_iff.2 ha0) hyi
  set b := a * y ^ j with hb
  have hbk : b ∈ k.1 := k.1.mul_mem ha (zpow_mem hyk j)
  have hnb : ‖b‖ = ‖a‖ * ‖y‖ ^ j := by rw [hb, norm_mul, norm_zpow]
  have hb1 : 1 ≤ ‖b‖ := by
    rw [hnb]
    calc (1 : ℝ) = ‖y‖ ^ (-j) * ‖y‖ ^ j := by rw [← zpow_add₀ hy0.ne']; simp
      _ ≤ ‖a‖ * ‖y‖ ^ j := by gcongr; rwa [zpow_neg, ← inv_zpow]
  have hb2 : ‖b‖ < ‖y‖⁻¹ := by
    rw [hnb]
    have h := mul_lt_mul_of_pos_right hj2 (zpow_pos hy0 j)
    calc ‖a‖ * ‖y‖ ^ j < ‖y‖⁻¹ ^ (j + 1) * ‖y‖ ^ j := h
      _ = ‖y‖⁻¹ := by rw [inv_zpow', ← zpow_add₀ hy0.ne']; simp
  have hbeq : ‖b‖ = 1 := by
    by_contra hne
    have hgt : 1 < ‖b‖ := lt_of_le_of_ne hb1 (Ne.symm hne)
    have hbi : ‖b⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hgt
    have := hle _ (k.1.inv_mem hbk) hbi
    rw [norm_inv] at this
    have h3 : ‖y‖⁻¹ ≤ ‖b‖ := by
      have := inv_anti₀ (by positivity) this
      rwa [inv_inv] at this
    linarith
  refine ⟨-j, ?_⟩
  have : ‖a‖ * ‖y‖ ^ j = 1 := hnb ▸ hbeq
  rw [zpow_neg]
  field_simp
  linarith [this]

theorem exists_inverse_pow_sub_one (f : ℕ) (hf : 0 < f) : ∃ nu : ℤ_[l], nu * ((l ^ f - 1 : ℕ) : ℤ_[l]) = 1 := by
  have hnd : ¬ l ∣ l ^ f - 1 := by
    intro h
    have h2 : l ∣ l ^ f := dvd_pow_self l hf.ne'
    have h1 : 1 ≤ l ^ f := Nat.one_le_pow _ _ hl.out.pos
    have := (Nat.dvd_sub_iff_right h1 h2).1 h
    exact hl.out.one_lt.ne' (Nat.dvd_one.1 this)
  have hc : l.Coprime (l ^ f - 1) := (Nat.Prime.coprime_iff_not_dvd hl.out).2 hnd
  have hu : IsUnit ((l ^ f - 1 : ℕ) : ℤ_[l]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 hc)
  obtain ⟨u, hu⟩ := hu
  exact ⟨(u⁻¹ : ℤ_[l]ˣ), by rw [← hu, Units.inv_mul]⟩
end PadicSections.G.PadicUnitPowSubOne
