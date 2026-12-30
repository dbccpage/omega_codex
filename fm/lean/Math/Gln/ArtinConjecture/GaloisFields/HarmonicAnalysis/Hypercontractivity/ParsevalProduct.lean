import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.Hypercontractivity.LocalCoefficientBound
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Pi
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.FourthMomentBound

lemma unif (M : ℕ) (ε' : ℝ) (hε : 0 < ε') : ∃ S0 : ℝ, 0 ≤ S0 ∧ ∀ r : ℝ, 0 ≤ r → r ≤ (2 : ℝ) ^ (-ε') → ∀ L : ℕ,
    ∑ k ∈ Finset.Icc 1 L, r ^ k * ((M : ℝ) * (1 + k) ^ M) ≤ r * S0 := by
  set ρ := (2 : ℝ) ^ (-ε')
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set g : ℕ → ℝ := fun k => ρ ^ k * ((M : ℝ) * (1 + k) ^ M)
  have hg0 : ∀ k, 0 ≤ g k := fun k => by positivity
  have hs : Summable g := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) M
      (r := ρ) (by rw [Real.norm_eq_abs, abs_of_pos hρ0]; exact hρ1)
    have h2 := (summable_nat_add_iff 1).2 h1
    have h3 := (h2.mul_left ((M : ℝ) / ρ))
    refine h3.congr fun k => ?_
    simp only [g]
    push_cast
    rw [pow_succ]
    field_simp
    ring
  refine ⟨(∑' k, g k) / ρ, by positivity, fun r hr0 hr L => ?_⟩
  calc ∑ k ∈ Finset.Icc 1 L, r ^ k * ((M : ℝ) * (1 + k) ^ M)
      ≤ ∑ k ∈ Finset.Icc 1 L, r / ρ * g k := Finset.sum_le_sum fun k hk => by
        have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
        simp only [g]
        have : r ^ k ≤ r / ρ * ρ ^ k := by
          obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
          rw [pow_succ, pow_succ]
          have : r ^ m ≤ ρ ^ m := pow_le_pow_left₀ hr0 hr m
          calc r ^ m * r ≤ ρ ^ m * r := mul_le_mul_of_nonneg_right this hr0
            _ = r / ρ * (ρ ^ m * ρ) := by field_simp
        calc r ^ k * ((M : ℝ) * (1 + k) ^ M) ≤ r / ρ * ρ ^ k * ((M : ℝ) * (1 + k) ^ M) :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ = _ := by ring
    _ = r / ρ * ∑ k ∈ Finset.Icc 1 L, g k := by rw [Finset.mul_sum]
    _ ≤ r / ρ * ∑' k, g k := mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun k _ => hg0 k) (by positivity)
    _ = r * ((∑' k, g k) / ρ) := by ring

lemma parseval_pi {V : Type} [Fintype V] [DecidableEq V] {G : V → Type} [∀ v, MeasurableSpace (G v)]
    (μ : ∀ v, Measure (G v)) [∀ v, IsProbabilityMeasure (μ v)] (d : V → ℕ) (e : ∀ v, Fin (d v) → G v → ℂ)
    (he : ∀ v a, Measurable (e v a)) (Mb : ℝ) (hMb0 : 0 ≤ Mb) (hMb : ∀ v a x, ‖e v a x‖ ≤ Mb)
    (hon : ∀ v a b, ∫ x, e v a x * conj (e v b x) ∂μ v = if a = b then 1 else 0)
    (c : (∀ v, Fin (d v)) → ℂ) :
    ∫ x, ‖∑ a, c a * ∏ v, e v (a v) (x v)‖ ^ 2 ∂Measure.pi μ = ∑ a, ‖c a‖ ^ 2 := by
  let Φ : (∀ v, Fin (d v)) → (∀ v, G v) → ℂ := fun a x => ∏ v, e v (a v) (x v)
  have hΦm : ∀ a, Measurable (Φ a) := fun a =>
    Finset.measurable_prod _ fun v _ => ((he v (a v)).comp (measurable_pi_apply v) :
      Measurable fun x : (∀ v, G v) => e v (a v) (x v))
  have hΦb : ∀ a x, ‖Φ a x‖ ≤ Mb ^ Fintype.card V := fun a x => by
    refine (Finset.norm_prod_le _ _).trans ?_
    calc ∏ v, ‖e v (a v) (x v)‖ ≤ ∏ _v : V, Mb := Finset.prod_le_prod₀ (fun v _ => norm_nonneg _) fun v _ => hMb _ _ _
      _ = _ := by simp
  have hΦon : ∀ a b, ∫ x, Φ a x * conj (Φ b x) ∂Measure.pi μ = if a = b then 1 else 0 := fun a b => by
    have e1 : ∀ x : (∀ v, G v), (∏ v, e v (a v) (x v)) * conj (∏ v, e v (b v) (x v)) =
        ∏ v, (e v (a v) (x v) * conj (e v (b v) (x v))) := fun x => by
      rw [map_prod, ← Finset.prod_mul_distrib]
    simp only [Φ, e1]
    rw [integral_fintype_prod_eq_prod (fun v y => e v (a v) y * conj (e v (b v) y))]
    simp only [hon]
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg hab]
      obtain ⟨v, hv⟩ : ∃ v, a v ≠ b v := by
        by_contra h; push_neg at h; exact hab (funext h)
      exact Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hv)
  exact parseval (Measure.pi μ) Φ hΦm _ hΦb hΦon c
end ArtinGaloisProofs.FourthMomentBound
