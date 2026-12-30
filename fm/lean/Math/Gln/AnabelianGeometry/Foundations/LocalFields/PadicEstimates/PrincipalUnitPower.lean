import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.PadicComplex.CyclotomicAction
import Gln.AnabelianGeometry.Foundations.LocalFields.PadicEstimates.MatrixInverse

noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory
variable {l : ℕ} [Fact l.Prime]

theorem padicComplex_norm_prime₁₁ : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := by
  have : (l : ℂ_[l]) = zc (l : ℤ_[l]) := by rw [map_natCast]
  rw [this, norm_padicInt_coe_padicComplex, PadicInt.norm_p]

theorem SnR_P_geom (x : ℂ_[l]) (hx : ‖x‖ = 1) (i : ℕ) : ‖x ^ i - 1‖ ≤ ‖x - 1‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e : x ^ (i + 1) - 1 = x * (x ^ i - 1) + (x - 1) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ le_rfl)
    rw [norm_mul, hx, one_mul]; exact ih

theorem norm_pow_prime_sub_one_le (x : ℂ_[l]) (hx : ‖x‖ = 1) (h : ‖x - 1‖ ≤ (l : ℝ)⁻¹) :
    ‖x ^ l - 1‖ ≤ (l : ℝ)⁻¹ * ‖x - 1‖ := by
  have e : ∑ i ∈ Finset.range l, x ^ i = (l : ℂ_[l]) + ∑ i ∈ Finset.range l, (x ^ i - 1) := by
    rw [Finset.sum_sub_distrib]; simp
  have hs : ‖∑ i ∈ Finset.range l, x ^ i‖ ≤ (l : ℝ)⁻¹ := by
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (le_of_eq (padicComplex_norm_prime₁₁ (l := l))) ?_)
    exact padicComplex_norm_finsetSum_le _ _ (by positivity) fun i _ => (SnR_P_geom x hx i).trans h
  rw [← geom_sum_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)

theorem SnR_P_pows (x : ℂ_[l]) (hx : ‖x‖ = 1) (h : ‖x - 1‖ ≤ (l : ℝ)⁻¹) (s : ℕ) :
    ‖x ^ (l ^ s) - 1‖ ≤ ((l : ℝ) ^ s)⁻¹ * ‖x - 1‖ := by
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  induction s with
  | zero => simp
  | succ s ih =>
    have hxs : ‖x ^ (l ^ s)‖ = 1 := by rw [norm_pow, hx, one_pow]
    have hle : ‖x ^ (l ^ s) - 1‖ ≤ (l : ℝ)⁻¹ := by
      refine ih.trans ?_
      have : ((l : ℝ) ^ s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hl1.le)
      nlinarith [norm_nonneg (x - 1)]
    rw [pow_succ, pow_mul]
    refine (norm_pow_prime_sub_one_le _ hxs hle).trans ?_
    rw [pow_succ, mul_inv]
    calc (l : ℝ)⁻¹ * ‖x ^ l ^ s - 1‖ ≤ (l : ℝ)⁻¹ * (((l : ℝ) ^ s)⁻¹ * ‖x - 1‖) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((l : ℝ) ^ s)⁻¹ * (l : ℝ)⁻¹ * ‖x - 1‖ := by ring

end PadicSections.G.SectionDatumSenTheory
