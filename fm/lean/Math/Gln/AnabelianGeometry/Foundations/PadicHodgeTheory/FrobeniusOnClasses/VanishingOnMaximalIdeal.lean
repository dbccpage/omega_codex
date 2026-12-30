import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusOnClasses.MapOnPoints
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
section FrF
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l}

theorem mem_and_norm_le_one_of_mem_integerSubring₂ {x : ℂ_[l]} (hx : x ∈ IntegerSubring₃ k) : x ∈ k.1 ∧ ‖x‖ ≤ 1 := by
  induction hx using Subring.closure_induction with
  | mem x h => exact h
  | zero => exact ⟨k.1.zero_mem, by simp⟩
  | one => exact ⟨k.1.one_mem, by simp⟩
  | add x y _ _ hx hy => exact ⟨k.1.add_mem hx.1 hy.1, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx.2 hy.2)⟩
  | neg x _ hx => exact ⟨k.1.neg_mem hx.1, by rw [norm_neg]; exact hx.2⟩
  | mul x y _ _ hx hy => exact ⟨k.1.mul_mem hx.1 hy.1, by rw [norm_mul]; exact mul_le_one₀ hx.2 (norm_nonneg _) hy.2⟩

theorem ringHom_eq_zero_of_norm_lt_one {B : Type} [Field B] [CharP B l] (ι : IntegerSubring₃ k →+* B) (w : IntegerSubring₃ k) (hw : ‖(w : ℂ_[l])‖ < 1) : ι w = 0 := by
  have hl0 : (0 : ℝ) < ‖(l : ℂ_[l])‖ := by
    rw [norm_pos_iff]; exact_mod_cast (Fact.out : l.Prime).ne_zero
  obtain ⟨N, hN⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hw).eventually (Iio_mem_nhds hl0) |>.exists
  have hwk := (mem_and_norm_le_one_of_mem_integerSubring₂ w.2).1
  have hlk : (l : ℂ_[l]) ∈ k.1 := by exact_mod_cast k.1.natCast_mem l
  have hl1 : (l : ℂ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  set y : ℂ_[l] := (w : ℂ_[l]) ^ N / l
  have hy : y ∈ IntegerSubring₃ k := Subring.subset_closure ⟨k.1.div_mem (k.1.pow_mem hwk N) hlk, by
    simp only [y, norm_div, norm_pow]; rw [div_le_one hl0]; exact hN.le⟩
  have hwy : w ^ N = (l : IntegerSubring₃ k) * ⟨y, hy⟩ := by
    apply Subtype.ext
    simp only [y, SubmonoidClass.coe_pow, Subring.coe_mul, Subring.coe_natCast]
    field_simp
  have h0 : ι w ^ N = 0 := by
    rw [← map_pow, hwy, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  exact pow_eq_zero_iff'.1 h0 |>.1
end FrF
end PadicSections.G.LocalCurveModels
