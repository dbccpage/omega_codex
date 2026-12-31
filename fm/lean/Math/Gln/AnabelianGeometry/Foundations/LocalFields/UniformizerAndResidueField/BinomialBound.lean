import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.UniformizerAndResidueField.Uniformizer
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.AxSenTate.FiniteOrbit
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.BinomialNormBound
open PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [hl : Fact l.Prime]

theorem nc (n : ℕ) : ‖(n : ℂ_[l])‖ ≤ 1 := by
  exact IsUltrametricDist.norm_natCast_le_one (R := ℂ_[l]) n

theorem ncl (n : ℕ) (h : l ∣ n) : ‖(n : ℂ_[l])‖ ≤ (l : ℝ)⁻¹ := by
  obtain ⟨t, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul, PadicSections.G.LocalFieldUniformizer.padicComplex_norm_prime₁₅]
  have := nc (l := l) t
  have : (0 : ℝ) ≤ (l : ℝ)⁻¹ := by positivity
  nlinarith

theorem norm_pow_prime_pow_sub_le_max (f : ℕ) (x y : ℂ_[l]) (hy : ‖y‖ ≤ 1) (hd : ‖x - y‖ ≤ 1) :
    ‖x ^ (l ^ f) - y ^ (l ^ f)‖ ≤ max ((l : ℝ)⁻¹ * ‖x - y‖) (‖x - y‖ ^ (l ^ f)) := by
  set q := l ^ f
  set h := x - y
  have hx : x = y + h := by simp [h]
  have hq : 0 < q := pow_pos hl.out.pos f
  have e : x ^ q - y ^ q = ∑ m ∈ Finset.range q, y ^ m * h ^ (q - m) * (q.choose m : ℂ_[l]) := by
    rw [hx, add_pow, Finset.sum_range_succ]; simp
  rw [e]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (le_max_of_le_right (by positivity)) ?_
  intro m hm
  rw [Finset.mem_range] at hm
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  have hy' : ‖y‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) hy
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, norm_one, mul_one]
    exact le_max_right _ _
  · apply le_max_of_le_left
    have hc : ‖(q.choose m : ℂ_[l])‖ ≤ (l : ℝ)⁻¹ :=
      ncl _ (Nat.Prime.dvd_choose_pow hl.out (Nat.pos_iff_ne_zero.1 hm0) (by omega))
    have hh : ‖h‖ ^ (q - m) ≤ ‖h‖ := by
      have : 1 ≤ q - m := by omega
      calc ‖h‖ ^ (q - m) ≤ ‖h‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hd this
        _ = ‖h‖ := pow_one _
    calc ‖y‖ ^ m * ‖h‖ ^ (q - m) * ‖(q.choose m : ℂ_[l])‖ ≤ 1 * ‖h‖ * (l : ℝ)⁻¹ := by
          gcongr
      _ = (l : ℝ)⁻¹ * ‖h‖ := by ring
end PadicSections.G.BinomialNormBound
