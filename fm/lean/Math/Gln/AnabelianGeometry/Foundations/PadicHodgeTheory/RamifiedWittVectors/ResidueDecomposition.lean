import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.RamificationIndex
noncomputable section
open Classical
namespace PadicSections.G.ResidueDecomposition
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate PadicSections.G.LocalFieldIntegersDefinitions PadicSections.G.LocalIntegersBasic

variable {l : ℕ} [hl : Fact l.Prime] {k : FinitePadicSubfield l}

set_option maxHeartbeats 1000000 in
theorem exists_eq_pow_add_uniformizer_mul (ϖ : k.1) (q : ℕ) (hU : IsUniformizerWithResiduePower k ϖ q) (ζ : LocalFieldIntegerSubring k)
    (hgen : ∀ z ∈ k.1, z ^ q = z → z ≠ 0 → ∃ i : ℕ, z = ((ζ : k.1) : ℂ_[l]) ^ i) (c : LocalFieldIntegerSubring k) :
    ∃ i : ℕ, ∃ c', c = ζ ^ i + (⟨ϖ, hU.2.1.le⟩ : LocalFieldIntegerSubring k) * c' ∨ c = (⟨ϖ, hU.2.1.le⟩ : LocalFieldIntegerSubring k) * c' := by
  set y : ℂ_[l] := (ϖ : ℂ_[l])
  have hy0 : y ≠ 0 := fun h => hU.1 (Subtype.ext h)
  have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy0
  set x : ℂ_[l] := ((c : k.1) : ℂ_[l])
  have hx : x ∈ k.1 := (c : k.1).2
  have hxn : ‖x‖ ≤ 1 := c.2
  have hsm : ∀ d ∈ k.1, ‖d‖ < 1 → ‖d / y‖ ≤ 1 := by
    intro d hd h
    rw [norm_div, div_le_one hyn]
    exact (hU.2.2.2 d hd).1 h
  rcases hxn.lt_or_eq with h | h
  · refine ⟨0, mkInteger (x / y) (k.1.div_mem hx ϖ.2) (hsm x hx h), Or.inr (integers_ext ?_)⟩
    rw [coe_coe_mul_integers]
    show x = y * (x / y)
    field_simp
  · obtain ⟨f, hf, hqf⟩ := hU.2.2.1
    have hq : ‖x ^ (l ^ f) - x‖ < 1 := by rw [← hqf]; exact (hU.2.2.2 x hx).2 h.le
    obtain ⟨z, hzk, hzq, hxz⟩ := PadicSections.G.TeichmullerRepresentative.teich k f hf x hx h hq
    have hz0 : z ≠ 0 := by
      rintro rfl; rw [sub_zero, h] at hxz; exact lt_irrefl _ hxz
    obtain ⟨i, hi⟩ := hgen z hzk (by rw [hqf]; exact hzq) hz0
    subst hi
    set d := x - ((ζ : k.1) : ℂ_[l]) ^ i
    have hdk : d ∈ k.1 := k.1.sub_mem hx (pow_mem (ζ : k.1).2 i)
    refine ⟨i, mkInteger (d / y) (k.1.div_mem hdk ϖ.2) (hsm d hdk hxz), Or.inl (integers_ext ?_)⟩
    rw [integers_coe_add, cpow, coe_coe_mul_integers]
    show x = ((ζ : k.1) : ℂ_[l]) ^ i + y * (d / y)
    field_simp
    simp [d]
end PadicSections.G.ResidueDecomposition
