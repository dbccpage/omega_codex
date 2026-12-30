import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.Statements
noncomputable section
open Classical
namespace PadicSections.G.FieldAsLocalization
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate PadicSections.G.LocalFieldIntegersDefinitions

variable {l : ℕ} [hl : Fact l.Prime]

theorem isLocalization_away_of_norm_lt_one (k : FinitePadicSubfield l) (w : LocalFieldIntegerSubring k) (hw0 : ((w : k.1) : ℂ_[l]) ≠ 0) (hw1 : ‖((w : k.1) : ℂ_[l])‖ < 1) :
    IsLocalization.Away w k.1 := by
  have hinj : Function.Injective (algebraMap (LocalFieldIntegerSubring k) k.1) := Subtype.val_injective
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, n, rfl⟩
    refine IsUnit.mk0 _ ?_
    simp only [map_pow]
    refine pow_ne_zero _ ?_
    intro h
    apply hw0
    have : ((w : k.1)) = 0 := h
    rw [this]; rfl
  · intro z
    by_cases hz : (z : ℂ_[l]) = 0
    · refine ⟨⟨0, 1⟩, ?_⟩
      have : z = 0 := Subtype.ext hz
      simp [this]
    · have hpos : 0 < ‖(z : ℂ_[l])‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hz)
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos hw1
      have hmem : z * (w : k.1) ^ n ∈ LocalFieldIntegerSubring k := by
        show ‖((z * (w : k.1) ^ n : k.1) : ℂ_[l])‖ ≤ 1
        push_cast
        rw [norm_mul, norm_pow]
        have := mul_lt_mul_of_pos_left hn (norm_pos_iff.2 hz)
        rw [mul_inv_cancel₀ (norm_pos_iff.2 hz).ne'] at this
        linarith
      refine ⟨⟨⟨_, hmem⟩, ⟨w ^ n, n, rfl⟩⟩, ?_⟩
      simp only [map_pow]
      rfl
  · intro x y h
    exact ⟨1, by simp [hinj h]⟩
end PadicSections.G.FieldAsLocalization
