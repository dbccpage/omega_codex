import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.NormalizedTrace.Union
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.NormalizedTrace.Density
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime]

theorem T3_closed (hG0 : G0) (N : ℕ) : IsClosed ((PadicCyclotomicLayer l N : Set ℂ_[l])) := by
  have : FiniteDimensional ℚ_[l] (PadicCyclotomicLayer l N) := ((hG0 l).2.2.2.1 N).1
  have h2 : FiniteDimensional ℚ_[l] (Subalgebra.toSubmodule (PadicCyclotomicLayer l N).toSubalgebra) := this
  exact Submodule.closed_of_finiteDimensional (Subalgebra.toSubmodule (PadicCyclotomicLayer l N).toSubalgebra)

theorem isLimitAlong_of {S : Set ℂ_[l]} {f : ℂ_[l] → ℂ_[l]} (A : ℝ) (hA : 0 ≤ A)
    (hf : ∀ u ∈ S, ∀ v ∈ S, ‖f u - f v‖ ≤ A * ‖u - v‖) {x r : ℂ_[l]}
    (h : ∀ η > 0, ∃ s ∈ S, ‖x - s‖ < η ∧ ‖r - f s‖ < η) :
    isAdherentPointOf S x ∧ isLimitAlong S f x r := by
  refine ⟨fun δ hδ => by obtain ⟨s, hs, h1, -⟩ := h δ hδ; exact ⟨s, hs, h1⟩, fun ε hε => ?_⟩
  set δ := ε / (2 * A + 2) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨δ, hδ0, fun t ht hxt => ?_⟩
  obtain ⟨s, hs, h1, h2⟩ := h δ hδ0
  have hst : ‖s - t‖ ≤ ‖x - s‖ + ‖x - t‖ := by
    calc ‖s - t‖ = ‖(x - t) - (x - s)‖ := by congr 1; ring
      _ ≤ ‖x - t‖ + ‖x - s‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  calc ‖r - f t‖ = ‖(r - f s) + (f s - f t)‖ := by congr 1; ring
    _ ≤ ‖r - f s‖ + ‖f s - f t‖ := norm_add_le _ _
    _ ≤ ‖r - f s‖ + A * (‖x - s‖ + ‖x - t‖) :=
        add_le_add le_rfl (le_trans (hf _ hs _ ht) (mul_le_mul_of_nonneg_left hst hA))
    _ ≤ δ + A * (2 * δ) := by
        have : A * (‖x - s‖ + ‖x - t‖) ≤ A * (2 * δ) := by
          apply mul_le_mul_of_nonneg_left _ hA; linarith
        linarith
    _ < ε := by
        rw [hδ, show ε / (2 * A + 2) + A * (2 * (ε / (2 * A + 2))) = ε * ((2 * A + 1) / (2 * A + 2)) by
          field_simp; ring]
        have : (2 * A + 1) / (2 * A + 2) < 1 := by rw [div_lt_one (by linarith)]; linarith
        nlinarith

theorem T3_Lbd (hG1 : G1) (ν N : ℕ) (hν : 2 ≤ ν) :
    (‖chosenPrimitiveRoot l N - 1‖ ^ l)⁻¹ ≤ (l : ℝ) ^ (((l : ℝ) ^ ν + 2) / (l : ℝ) ^ N) ∧
    (‖chosenPrimitiveRoot l N - 1‖ ^ (l + l ^ ν))⁻¹ ≤ (l : ℝ) ^ (((l : ℝ) ^ ν + 2) / (l : ℝ) ^ N) := by
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).two_le
  have hq := T3a_P hG1 N _ (chosenPrimitiveRoot_spec (l := l) N)
  set e := 1 / ((l : ℝ) ^ N * (l - 1)) with he
  have hlN : 0 < (l : ℝ) ^ N := by positivity
  have he0 : 0 < e := by rw [he]; apply div_pos one_pos; apply mul_pos hlN; linarith
  have hpow : ∀ n : ℕ, (‖chosenPrimitiveRoot l N - 1‖ ^ n)⁻¹ = (l : ℝ) ^ (e * n) := by
    intro n
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_neg (by linarith)]
    congr 1; ring
  have hmono : ∀ a b : ℝ, a ≤ b → (l : ℝ) ^ a ≤ (l : ℝ) ^ b := fun a b h =>
    Real.rpow_le_rpow_of_exponent_le hl1.le h
  have hlnu : (l : ℝ) ^ ν ≥ l ^ 2 := pow_le_pow_right₀ hl1.le hν
  have key : e * ((l + l ^ ν : ℕ) : ℝ) ≤ ((l : ℝ) ^ ν + 2) / (l : ℝ) ^ N := by
    push_cast
    rw [he, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (mul_pos hlN (by linarith)) hlN]
    have : ((l : ℝ) + (l : ℝ) ^ ν) ≤ ((l : ℝ) ^ ν + 2) * (l - 1) := by nlinarith
    nlinarith
  have k2 : e * (l : ℝ) ≤ e * ((l + l ^ ν : ℕ) : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ he0.le; push_cast; have := pow_pos (by linarith : (0:ℝ) < l) ν; linarith
  refine ⟨?_, ?_⟩
  · rw [hpow]; exact hmono _ _ (le_trans k2 key)
  · rw [hpow]; exact hmono _ _ key

end PadicSections.G.SectionDatumSenTheory
