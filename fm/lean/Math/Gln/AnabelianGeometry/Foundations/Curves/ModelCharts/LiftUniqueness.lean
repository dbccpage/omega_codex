import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.LiftUniquenessStatement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
theorem frobeniusSqFixedLiftUnique_holds : FrobeniusSqFixedLiftUnique := by
  intro l _ Ω κ _ _ b c c' hr hx hy
  have hO : ∀ d : Ω, d ∈ b.O ↔ ‖b.j d‖ ≤ 1 := b.ok.2.2.1
  have hxn : ‖b.j c‖ ≤ 1 := (hO _).1 c.2
  have hyn : ‖b.j c'‖ ≤ 1 := (hO _).1 c'.2
  have hxy : ‖b.j c - b.j c'‖ < 1 := by
    have hmem : (c : Ω) - c' ∈ b.O := b.O.sub_mem c.2 c'.2
    have hle : ‖b.j c - b.j c'‖ ≤ 1 := by rw [← map_sub]; exact (hO _).1 hmem
    refine lt_of_le_of_ne hle fun h1 => ?_
    have hne : (c : Ω) - c' ≠ 0 := by
      intro h0
      rw [← map_sub, h0, map_zero, norm_zero] at h1
      exact zero_ne_one h1
    have hinv : ((c : Ω) - c')⁻¹ ∈ b.O := by
      rw [hO, map_inv₀, norm_inv, map_sub, h1, inv_one]
    have hu : IsUnit (c - c' : b.O) := by
      refine IsUnit.of_mul_eq_one (⟨_, hinv⟩ : b.O) (Subtype.ext ?_)
      show ((c : Ω) - c') * ((c : Ω) - c')⁻¹ = 1
      exact mul_inv_cancel₀ hne
    have := hu.map b.r
    rw [map_sub, hr, sub_self] at this
    exact not_isUnit_zero this
  set x := b.j c with hxdef
  set y := b.j c' with hydef
  set N := l ^ 2 with hN
  have hl : ‖(l : ℂ_[l])‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[l] ℂ_[l]), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have hpow : ∀ i : ℕ, ‖x ^ i - y ^ i‖ ≤ ‖x - y‖ := by
    intro i
    rw [← Commute.geom_sum₂_mul (Commute.all x y), norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
    rw [norm_mul, norm_pow, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hxn) (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hyn)
  set g := ∑ i ∈ Finset.range N, x ^ i * y ^ (N - 1 - i) with hgdef
  have hg : g * (x - y) = x ^ N - y ^ N := Commute.geom_sum₂_mul (Commute.all x y) N
  have e1 : ∀ i ∈ Finset.range N, y ^ i * y ^ (N - 1 - i) = y ^ (N - 1) := fun i hi => by
    rw [← pow_add]
    congr 1
    have := Finset.mem_range.1 hi
    omega
  have hsum : ∑ i ∈ Finset.range N, (x ^ i - y ^ i) * y ^ (N - 1 - i) = g - N * y ^ (N - 1) := by
    rw [Finset.sum_congr rfl (fun i _ => sub_mul (x ^ i) (y ^ i) _), Finset.sum_sub_distrib, Finset.sum_congr rfl e1,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hgsub : ‖g - N * y ^ (N - 1)‖ ≤ ‖x - y‖ := by
    rw [← hsum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hyn)).trans (hpow i)
  have hNn : ‖(N : ℂ_[l]) * y ^ (N - 1)‖ < 1 := by
    rw [norm_mul, hN, Nat.cast_pow, norm_pow]
    calc ‖(l : ℂ_[l])‖ ^ 2 * ‖y ^ (l ^ 2 - 1)‖ ≤ ‖(l : ℂ_[l])‖ ^ 2 :=
          mul_le_of_le_one_right (by positivity) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hyn)
      _ < 1 := pow_lt_one₀ (norm_nonneg _) hl (by norm_num)
  have hgn : ‖g‖ < 1 := by
    have : g = (g - N * y ^ (N - 1)) + N * y ^ (N - 1) := by ring
    rw [this]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (lt_of_le_of_lt hgsub hxy) hNn)
  have key : ‖x - y‖ = ‖g‖ * ‖x - y‖ := by rw [← norm_mul, hg, hx, hy]
  have h0 : ‖x - y‖ = 0 := by
    by_contra h0
    have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have h2 := mul_lt_of_lt_one_left hpos hgn
    rw [← key] at h2
    exact lt_irrefl _ h2
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)
end PadicSections.G.LocalCurveModels
